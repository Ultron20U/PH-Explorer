#!/usr/bin/env python3
"""
Local backend, media stream proxy, Turbo Downloader, and static server for PH Explorer.
Endpoints:
  - GET  /api/health           : Health check
  - GET  /api/hottest          : Hottest videos in IP location or chosen country (?cc=...)
  - GET  /api/search           : Full Pornhub /video/search with relevance/views/rating/newest/longest
  - GET  /api/autocomplete     : Live search & performer autocomplete suggestions
  - GET  /api/performer        : Dedicated Pornstar / Model / Channel profile & video feed
  - GET  /api/video            : Watch-page streams (HLS + MP4), chapters, peaks, related, comments
  - GET  /api/comments         : Popular / Newest comment fetching & pagination
  - GET  /api/downloads        : Active Turbo Download jobs + Offline Library items
  - POST /api/downloads/start  : Start multi-threaded Turbo MP4 download to Chores/Downloads
  - POST /api/downloads/cancel : Cancel an active Turbo Download job
  - POST /api/downloads/delete : Delete a local downloaded file
  - GET  /api/local_video      : HTTP 206 Range streaming for downloaded local .mp4 files
  - GET  /api/hls              : Same-origin HLS (.m3u8 / .ts) proxy with Referer injection
  - GET  /api/stream           : Range-enabled (HTTP 206) CDN MP4 stream & browser-download proxy
  - GET  /api/thumb            : Thumbnail image proxy fallback
"""

import gzip
import hashlib
import html as html_lib
import http.client
import http.cookiejar
import json
import os
import re
import math
import secrets
import select
import shutil
import socket
import ssl
import struct
import subprocess
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
import webbrowser
import zipfile
import zlib
from concurrent.futures import ThreadPoolExecutor, as_completed
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

PORT = int(os.environ.get("PORT", "8765"))
APP_VERSION = "1.7.1"
GITHUB_REPO = "Ultron20U/PH-Explorer"
GITHUB_LATEST_RELEASE_URL = f"https://github.com/{GITHUB_REPO}/releases/latest"
SUPPORT_RELAY_URL = (
    os.environ.get("PHE_SUPPORT_RELAY_URL")
    or "https://phexplorer-support.phexplorer-r08fov.workers.dev"
).strip().rstrip("/")
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
DATA_DIR = os.environ.get("PHE_DATA_DIR") or BASE_DIR
IS_ANDROID = bool(
    os.environ.get("PHE_DATA_DIR")
    or hasattr(sys, "getandroidapilevel")
    or "ANDROID_ROOT" in os.environ
)
DOWNLOADS_DIR = os.path.join(DATA_DIR, "Downloads")
DOWNLOADS_INDEX_PATH = os.path.join(DOWNLOADS_DIR, "downloads_index.json")

# Single shared SSL context so Android/Desktop never re-loads CA certs from disk per request
_SSL_CTX = ssl.create_default_context()

USER_AGENT = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
    "AppleWebKit/537.36 (KHTML, like Gecko) "
    "Chrome/124.0.0.0 Safari/537.36"
)

_CACHE_LOCK = threading.RLock()
_CACHE = {}
CACHE_TTL_SECONDS = 300
_WATCH_SESSIONS = {}
_WATCH_SESSIONS_MAX = 64
_AUTOCOMPLETE_SESSION = {"ts": 0, "opener": None, "token": ""}

_DOWNLOAD_LOCK = threading.RLock()
_DOWNLOAD_JOBS = {}  # job_id -> dict
MAX_ACTIVE_DOWNLOADS = 2

_RECENT_ERRORS_LOCK = threading.Lock()
_RECENT_SERVER_ERRORS = []  # last 30 sanitized error dicts


def _sanitize_diag_text(msg):
    s = str(msg or "")
    s = re.sub(r"[A-Za-z]:\\Users\\[^\\/\s\"']+", r"C:\\Users\\<user>", s)
    s = re.sub(r"/(?:home|Users)/[^/\s\"']+", "/home/<user>", s)
    return s[:420]


def record_server_error(endpoint, exc, status=500):
    if isinstance(exc, (BrokenPipeError, ConnectionResetError, ConnectionAbortedError)):
        return
    entry = {
        "ts": int(time.time()),
        "endpoint": str(endpoint or "")[:80],
        "status": int(status or 500),
        "type": exc.__class__.__name__,
        "message": _sanitize_diag_text(exc),
    }
    with _RECENT_ERRORS_LOCK:
        _RECENT_SERVER_ERRORS.append(entry)
        if len(_RECENT_SERVER_ERRORS) > 30:
            del _RECENT_SERVER_ERRORS[:-30]


def get_recent_server_errors():
    with _RECENT_ERRORS_LOCK:
        return list(_RECENT_SERVER_ERRORS)


def _safe_int(val, default=1, min_v=None, max_v=None):
    try:
        n = int(str(val).strip())
    except Exception:
        n = default
    if min_v is not None and n < min_v:
        n = min_v
    if max_v is not None and n > max_v:
        n = max_v
    return n


def cache_get(key, ttl=CACHE_TTL_SECONDS):
    with _CACHE_LOCK:
        entry = _CACHE.get(key)
        if not entry:
            return None
        ts, val = entry
        if time.time() - ts > ttl:
            _CACHE.pop(key, None)
            return None
        return val


def cache_set(key, val):
    with _CACHE_LOCK:
        if len(_CACHE) > 600:
            # Evict oldest third rather than wiping entire cache at once
            oldest = sorted(_CACHE.items(), key=lambda kv: kv[1][0])[:200]
            for k, _ in oldest:
                _CACHE.pop(k, None)
        _CACHE[key] = (time.time(), val)


def _set_watch_session(vkey, sess_dict):
    with _CACHE_LOCK:
        if vkey in _WATCH_SESSIONS:
            _WATCH_SESSIONS.pop(vkey, None)
        _WATCH_SESSIONS[vkey] = sess_dict
        while len(_WATCH_SESSIONS) > _WATCH_SESSIONS_MAX:
            oldest_k = next(iter(_WATCH_SESSIONS))
            _WATCH_SESSIONS.pop(oldest_k, None)


def _get_watch_session(vkey):
    with _CACHE_LOCK:
        return _WATCH_SESSIONS.get(vkey)


def _parse_version_tuple(v_str):
    nums = [int(x) for x in re.findall(r"\d+", str(v_str or "").strip())]
    while len(nums) < 3:
        nums.append(0)
    return tuple(nums[:4])


class _NoRedirectHandler(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def check_github_latest_release(force=False):
    if not force:
        cached = cache_get("github_latest_release", ttl=1800)
        if cached:
            return cached

    api_url = f"https://api.github.com/repos/{GITHUB_REPO}/releases/latest"
    tag_name = ""
    rel_name = ""
    tag_url = GITHUB_LATEST_RELEASE_URL
    published_at = ""
    last_err = ""

    try:
        req = urllib.request.Request(
            api_url,
            headers={
                "Accept": "application/vnd.github+json",
                "User-Agent": f"PH-Explorer/{APP_VERSION}",
            },
        )
        with urllib.request.urlopen(req, timeout=6) as resp:
            data = json.loads(resp.read().decode("utf-8", errors="replace"))
            tag_name = str(data.get("tag_name") or "").strip()
            rel_name = str(data.get("name") or tag_name).strip()
            tag_url = str(data.get("html_url") or GITHUB_LATEST_RELEASE_URL).strip()
            published_at = str(data.get("published_at") or "").strip()
    except Exception as exc:
        last_err = str(exc)

    # Zero-rate-limit fallback via GitHub /releases/latest 302 redirect Location header
    if not tag_name:
        try:
            opener = urllib.request.build_opener(_NoRedirectHandler())
            req = urllib.request.Request(
                GITHUB_LATEST_RELEASE_URL,
                headers={"User-Agent": f"PH-Explorer/{APP_VERSION}"},
            )
            try:
                with opener.open(req, timeout=6) as resp:
                    final_u = resp.geturl() or ""
                    m = re.search(r"/releases/tag/([^/?#]+)", final_u)
                    if m:
                        tag_name = urllib.parse.unquote(m.group(1)).strip()
            except urllib.error.HTTPError as he:
                loc = he.headers.get("Location") or ""
                m = re.search(r"/releases/tag/([^/?#]+)", loc)
                if m:
                    tag_name = urllib.parse.unquote(m.group(1)).strip()
                    tag_url = urllib.parse.urljoin("https://github.com", loc)
                else:
                    last_err = f"HTTP {he.code}"
        except Exception as exc:
            last_err = str(exc)

    if not tag_name:
        return {
            "ok": False,
            "current_version": APP_VERSION,
            "latest_version": APP_VERSION,
            "latest_tag": f"v{APP_VERSION}",
            "release_name": "",
            "release_url": GITHUB_LATEST_RELEASE_URL,
            "tag_url": GITHUB_LATEST_RELEASE_URL,
            "update_available": False,
            "error": last_err or "Could not reach GitHub",
        }

    latest_ver = tag_name.lstrip("vV").strip() or APP_VERSION
    final_tag = tag_name if tag_name.lower().startswith("v") else f"v{latest_ver}"
    is_newer = _parse_version_tuple(latest_ver) > _parse_version_tuple(APP_VERSION)
    result = {
        "ok": True,
        "current_version": APP_VERSION,
        "latest_version": latest_ver,
        "latest_tag": final_tag,
        "release_name": rel_name or tag_name,
        "release_url": GITHUB_LATEST_RELEASE_URL,
        "tag_url": tag_url or GITHUB_LATEST_RELEASE_URL,
        "apk_download_url": f"https://github.com/{GITHUB_REPO}/releases/download/{final_tag}/PH-Explorer-Android.apk",
        "zip_download_url": f"https://github.com/{GITHUB_REPO}/releases/download/{final_tag}/PH-Explorer-Desktop.zip",
        "published_at": published_at,
        "update_available": bool(is_newer),
    }
    cache_set("github_latest_release", result)
    return result


def is_allowed_media_host(url):
    host = (urllib.parse.urlsplit(url).hostname or "").lower()
    return (
        host == "pornhub.com"
        or host.endswith(".pornhub.com")
        or host == "phncdn.com"
        or host.endswith(".phncdn.com")
    )


_KA_POOL_LOCK = threading.Lock()
_KA_POOL = {}  # (scheme, host, port, doh_flag) -> list[(ts, conn)]
_KA_IDLE_TTL = 45.0
_SYS_PROXY_CACHE = {"ts": 0.0, "active": False, "opener": None, "noredir_opener": None}
_NET_CFG_LOCK = threading.Lock()
_NET_CFG_MEM = None
_DOH_DNS_CACHE = {}  # host -> (ts, ip_str)
_DOH_LOCK = threading.Lock()


def _net_config_path():
    os.makedirs(DOWNLOADS_DIR, exist_ok=True)
    return os.path.join(DOWNLOADS_DIR, "net_config.json")


def get_net_config():
    global _NET_CFG_MEM
    with _NET_CFG_LOCK:
        if _NET_CFG_MEM is not None:
            return dict(_NET_CFG_MEM)
        p = _net_config_path()
        cfg = {"doh_enabled": False, "doh_provider": "cloudflare", "swr_feed_cache": True}
        if os.path.isfile(p):
            try:
                with open(p, "r", encoding="utf-8") as f:
                    d = json.load(f)
                if isinstance(d, dict):
                    cfg["doh_enabled"] = bool(d.get("doh_enabled", False))
                    prov = str(d.get("doh_provider") or "cloudflare").lower()
                    cfg["doh_provider"] = prov if prov in ("cloudflare", "google") else "cloudflare"
                    cfg["swr_feed_cache"] = bool(d.get("swr_feed_cache", True))
            except Exception:
                pass
        _NET_CFG_MEM = cfg
        return dict(cfg)


def set_net_config(updates):
    global _NET_CFG_MEM
    cur = get_net_config()
    if "doh_enabled" in updates:
        cur["doh_enabled"] = bool(updates["doh_enabled"])
    if "doh_provider" in updates:
        prov = str(updates["doh_provider"] or "cloudflare").lower()
        cur["doh_provider"] = prov if prov in ("cloudflare", "google") else "cloudflare"
    if "swr_feed_cache" in updates:
        cur["swr_feed_cache"] = bool(updates["swr_feed_cache"])
    if "swr_enabled" in updates:
        cur["swr_feed_cache"] = bool(updates["swr_enabled"])
    with _NET_CFG_LOCK:
        _NET_CFG_MEM = dict(cur)
        p = _net_config_path()
        tmp = p + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(cur, f, indent=2)
        os.replace(tmp, p)
    with _DOH_LOCK:
        _DOH_DNS_CACHE.clear()
    return dict(cur)


def _resolve_host_via_doh(host, timeout=5.0):
    """Resolve A-record via encrypted HTTPS to 1.1.1.1 or 8.8.8.8 (bypasses ISP DNS poisoning without a VPN)."""
    host = (host or "").strip().lower()
    if not host or re.match(r"^\d+\.\d+\.\d+\.\d+$", host):
        return host
    now = time.time()
    with _DOH_LOCK:
        hit = _DOH_DNS_CACHE.get(host)
        if hit and now - hit[0] < 600:
            return hit[1]

    cfg = get_net_config()
    providers = (
        [("1.1.1.1", "cloudflare-dns.com", f"/dns-query?name={urllib.parse.quote(host)}&type=A"),
         ("8.8.8.8", "dns.google", f"/resolve?name={urllib.parse.quote(host)}&type=A")]
        if cfg.get("doh_provider") != "google"
        else [("8.8.8.8", "dns.google", f"/resolve?name={urllib.parse.quote(host)}&type=A"),
              ("1.1.1.1", "cloudflare-dns.com", f"/dns-query?name={urllib.parse.quote(host)}&type=A")]
    )
    for ip_addr, sni_host, path_q in providers:
        raw_sock = None
        tls_sock = None
        try:
            raw_sock = socket.create_connection((ip_addr, 443), timeout=timeout)
            tls_sock = _SSL_CTX.wrap_socket(raw_sock, server_hostname=sni_host)
            req_bytes = (
                f"GET {path_q} HTTP/1.1\r\n"
                f"Host: {sni_host}\r\n"
                f"Accept: application/dns-json\r\n"
                f"Connection: close\r\n\r\n"
            ).encode("ascii")
            tls_sock.sendall(req_bytes)
            chunks = []
            while True:
                b = tls_sock.recv(16384)
                if not b:
                    break
                chunks.append(b)
            raw_resp = b"".join(chunks)
            body_bytes = raw_resp.split(b"\r\n\r\n", 1)[-1]
            # Handle simple chunked transfer if present
            if b"transfer-encoding: chunked" in raw_resp.split(b"\r\n\r\n", 1)[0].lower():
                m_json = re.search(rb"(\{.*\})", body_bytes, re.S)
                if m_json:
                    body_bytes = m_json.group(1)
            data = json.loads(body_bytes.decode("utf-8", "ignore"))
            for ans in data.get("Answer") or []:
                if ans.get("type") == 1 and re.match(r"^\d+\.\d+\.\d+\.\d+$", str(ans.get("data") or "")):
                    resolved_ip = str(ans["data"])
                    with _DOH_LOCK:
                        _DOH_DNS_CACHE[host] = (now, resolved_ip)
                    return resolved_ip
        except Exception:
            pass
        finally:
            for s in (tls_sock, raw_sock):
                if s is not None:
                    try:
                        s.close()
                    except Exception:
                        pass
    return host


class _DohHTTPSConnection(http.client.HTTPSConnection):
    """HTTPSConnection that connects TCP to a DoH-resolved IP while preserving TLS SNI & hostname verification."""
    def __init__(self, host, port=443, resolved_ip="", timeout=12, context=None):
        super().__init__(host, port or 443, timeout=timeout, context=context)
        self._resolved_ip = resolved_ip or host

    def connect(self):
        raw_sock = socket.create_connection((self._resolved_ip, self.port), self.timeout)
        try:
            raw_sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        except Exception:
            pass
        if self._tunnel_host:
            self.sock = raw_sock
            self._tunnel()
            server_hostname = self._tunnel_host
        else:
            server_hostname = self.host
        self.sock = self._context.wrap_socket(raw_sock, server_hostname=server_hostname)


def _get_system_proxy_opener(follow_redirects=True):
    """If the user has an OS HTTP/HTTPS proxy (e.g. Clash/v2ray/VPN proxy), route consistently through it so pornhub.com and phncdn.com share the same egress IP."""
    if IS_ANDROID:
        return None
    now = time.time()
    if now - _SYS_PROXY_CACHE["ts"] < 30.0:
        if not _SYS_PROXY_CACHE["active"]:
            return None
        return _SYS_PROXY_CACHE["opener"] if follow_redirects else _SYS_PROXY_CACHE["noredir_opener"]
    try:
        px = urllib.request.getproxies() or {}
        has_px = bool(px.get("http") or px.get("https"))
        opener = (
            urllib.request.build_opener(
                urllib.request.ProxyHandler(px),
                urllib.request.HTTPSHandler(context=_SSL_CTX),
            )
            if has_px
            else None
        )
        noredir = (
            urllib.request.build_opener(
                urllib.request.ProxyHandler(px),
                urllib.request.HTTPSHandler(context=_SSL_CTX),
                _NoRedirectHandler(),
            )
            if has_px
            else None
        )
        _SYS_PROXY_CACHE["ts"] = now
        _SYS_PROXY_CACHE["active"] = has_px
        _SYS_PROXY_CACHE["opener"] = opener
        _SYS_PROXY_CACHE["noredir_opener"] = noredir
        if not has_px:
            return None
        return opener if follow_redirects else noredir
    except Exception:
        _SYS_PROXY_CACHE["ts"] = now
        _SYS_PROXY_CACHE["active"] = False
        _SYS_PROXY_CACHE["opener"] = None
        _SYS_PROXY_CACHE["noredir_opener"] = None
        return None


def _ka_checkout(scheme, host, port, timeout):
    doh_on = bool(get_net_config().get("doh_enabled"))
    key = (scheme, host, port, doh_on)
    now = time.time()
    with _KA_POOL_LOCK:
        bucket = _KA_POOL.get(key)
        while bucket:
            ts, conn = bucket.pop()
            if now - ts < _KA_IDLE_TTL and getattr(conn, "sock", None) is not None:
                try:
                    conn.timeout = timeout
                    conn.sock.settimeout(timeout)
                    return conn, True
                except Exception:
                    try:
                        conn.close()
                    except Exception:
                        pass
    if scheme == "https":
        if doh_on:
            target_ip = _resolve_host_via_doh(host, timeout=min(5.0, timeout))
            return _DohHTTPSConnection(host, port or 443, resolved_ip=target_ip, timeout=timeout, context=_SSL_CTX), False
        return http.client.HTTPSConnection(host, port or 443, timeout=timeout, context=_SSL_CTX), False
    return http.client.HTTPConnection(host, port or 80, timeout=timeout), False


def _ka_checkin(scheme, host, port, conn):
    if getattr(conn, "sock", None) is None:
        return
    doh_on = isinstance(conn, _DohHTTPSConnection)
    key = (scheme, host, port, doh_on)
    with _KA_POOL_LOCK:
        bucket = _KA_POOL.setdefault(key, [])
        if len(bucket) < 16:
            bucket.append((time.time(), conn))
        else:
            try:
                conn.close()
            except Exception:
                pass


def _decompress_http_body(raw_bytes, encoding):
    enc = (encoding or "").lower().strip()
    if not raw_bytes:
        return b""
    try:
        if "gzip" in enc:
            return gzip.decompress(raw_bytes)
        if "deflate" in enc:
            try:
                return zlib.decompress(raw_bytes)
            except zlib.error:
                return zlib.decompress(raw_bytes, -zlib.MAX_WBITS)
    except Exception:
        return raw_bytes
    return raw_bytes


class _KaCookieSession:
    """Lightweight thread-safe cookie jar backed by our Keep-Alive HTTPS pool."""
    def __init__(self):
        self._lock = threading.Lock()
        self.cookies = {"accessAgeDisclaimerPH": "1"}

    def update_from_set_cookies(self, raw_set_cookies):
        if not raw_set_cookies:
            return
        with self._lock:
            for hdr in raw_set_cookies:
                pair = hdr.split(";", 1)[0].strip()
                if "=" in pair:
                    k, v = pair.split("=", 1)
                    k = k.strip()
                    if k:
                        self.cookies[k] = v.strip()

    def header_value(self):
        with self._lock:
            return "; ".join(f"{k}={v}" for k, v in self.cookies.items())


def ka_fetch_bytes(url, headers=None, timeout=12, retries=2, cookie_session=None):
    """Fast Keep-Alive HTTP/HTTPS GET with redirect handling, cookie jar, gzip & stale-socket retry."""
    cur_url = url
    base_headers = {
        "User-Agent": USER_AGENT,
        "Accept-Encoding": "gzip, deflate",
        "Connection": "keep-alive",
    }
    if headers:
        base_headers.update(headers)

    px_opener = _get_system_proxy_opener(follow_redirects=(cookie_session is None))
    if px_opener is not None:
        if cookie_session is None:
            req = urllib.request.Request(cur_url, headers=dict(base_headers))
            with px_opener.open(req, timeout=timeout) as resp:
                raw = resp.read()
                rhdrs = {k.lower(): v for k, v in resp.headers.items()}
                return _decompress_http_body(raw, rhdrs.get("content-encoding", "")), rhdrs
        for _hop in range(5):
            req_headers = dict(base_headers)
            if "Cookie" not in req_headers:
                req_headers["Cookie"] = cookie_session.header_value()
            req = urllib.request.Request(cur_url, headers=req_headers)
            try:
                with px_opener.open(req, timeout=timeout) as resp:
                    sc = resp.headers.get_all("Set-Cookie") or []
                    if sc:
                        cookie_session.update_from_set_cookies(sc)
                    raw = resp.read()
                    rhdrs = {k.lower(): v for k, v in resp.headers.items()}
                    return _decompress_http_body(raw, rhdrs.get("content-encoding", "")), rhdrs
            except urllib.error.HTTPError as he:
                sc = he.headers.get_all("Set-Cookie") or [] if he.headers else []
                if sc:
                    cookie_session.update_from_set_cookies(sc)
                if he.code in (301, 302, 303, 307, 308) and he.headers and he.headers.get("Location"):
                    cur_url = urllib.parse.urljoin(cur_url, he.headers.get("Location"))
                    continue
                raise
        raise RuntimeError("Too many proxy redirects")

    for _hop in range(5):
        sp = urllib.parse.urlsplit(cur_url)
        scheme = (sp.scheme or "https").lower()
        host = sp.hostname or ""
        port = sp.port or (443 if scheme == "https" else 80)
        path_q = (sp.path or "/") + (f"?{sp.query}" if sp.query else "")

        req_headers = dict(base_headers)
        if cookie_session is not None and "Cookie" not in req_headers:
            req_headers["Cookie"] = cookie_session.header_value()

        last_exc = None
        resp_status = 0
        resp_headers = {}
        set_cookies = []
        body = b""
        for attempt in range(retries + 1):
            conn, was_reused = _ka_checkout(scheme, host, port, timeout)
            try:
                conn.request("GET", path_q, headers=req_headers)
                resp = conn.getresponse()
                resp_status = resp.status
                resp_headers = {k.lower(): v for k, v in resp.getheaders()}
                if cookie_session is not None and hasattr(resp, "msg") and resp.msg is not None:
                    set_cookies = resp.msg.get_all("Set-Cookie") or []
                body = resp.read()
                conn_hdr = resp_headers.get("connection", "").lower()
                if "close" not in conn_hdr and not resp.will_close:
                    _ka_checkin(scheme, host, port, conn)
                else:
                    conn.close()
                last_exc = None
                break
            except Exception as exc:
                last_exc = exc
                try:
                    conn.close()
                except Exception:
                    pass
                if not was_reused and attempt >= retries:
                    break
                if not was_reused:
                    time.sleep(0.2 * (attempt + 1))

        if last_exc is not None:
            raise last_exc

        if cookie_session is not None and set_cookies:
            cookie_session.update_from_set_cookies(set_cookies)

        if resp_status in (301, 302, 303, 307, 308):
            loc = resp_headers.get("location")
            if loc:
                cur_url = urllib.parse.urljoin(cur_url, loc)
                continue

        if resp_status >= 400:
            raise urllib.error.HTTPError(cur_url, resp_status, f"HTTP {resp_status}", resp_headers, None)

        return _decompress_http_body(body, resp_headers.get("content-encoding", "")), resp_headers

    raise RuntimeError("Too many redirects")


def make_opener():
    return _KaCookieSession()


def http_get_text(url, timeout=12, opener=None, extra_headers=None):
    headers = {
        "User-Agent": USER_AGENT,
        "Accept-Language": "en-US,en;q=0.9",
    }
    if opener is None:
        headers["Cookie"] = "accessAgeDisclaimerPH=1"
    if extra_headers:
        headers.update(extra_headers)
    sess = opener if isinstance(opener, _KaCookieSession) else None
    raw, _ = ka_fetch_bytes(url, headers=headers, timeout=timeout, retries=2, cookie_session=sess)
    return raw.decode("utf-8", "ignore")


def http_get_json(url, timeout=10, opener=None, extra_headers=None):
    return json.loads(
        http_get_text(url, timeout=timeout, opener=opener, extra_headers=extra_headers)
    )


def parse_duration_seconds(dur_str):
    parts = [p for p in str(dur_str or "").strip().split(":") if p.isdigit()]
    if not parts:
        return 0
    sec = 0
    for p in parts:
        sec = sec * 60 + int(p)
    return sec


def parse_compact_views(v_str):
    if not v_str:
        return 0
    s = str(v_str).strip().upper().replace(",", "")
    mult = 1
    if s.endswith("M"):
        mult = 1_000_000
        s = s[:-1]
    elif s.endswith("K"):
        mult = 1_000
        s = s[:-1]
    elif s.endswith("B"):
        mult = 1_000_000_000
        s = s[:-1]
    try:
        return int(float(s) * mult)
    except ValueError:
        return 0


def slugify_performer(name):
    s = re.sub(r"[^a-z0-9]+", "-", (name or "").strip().lower()).strip("-")
    return s


def sanitize_profile_path(raw_path):
    if not raw_path:
        return ""
    p = urllib.parse.urlsplit(raw_path.strip()).path
    m = re.match(r"^/(pornstar|model|channels|users)/([a-zA-Z0-9._-]+)", p)
    return f"/{m.group(1)}/{m.group(2)}" if m else ""


def extract_verified_badge(fragment):
    """Detect Pornhub verified / content-partner / model badges in an HTML snippet."""
    if not fragment:
        return False, ""
    m = re.search(
        r'<(?:span|i|div)[^>]*class="[^"]*(?:verified-icon|verified-user|producer-icon|channel-icon|\bverified\b)[^"]*"[^>]*>',
        fragment,
        re.I,
    )
    if not m:
        return False, ""
    tag = m.group(0)
    t_m = re.search(r'data-title="([^"]+)"', tag, re.I) or re.search(r'title="([^"]+)"', tag, re.I)
    label = html_lib.unescape(t_m.group(1)).strip() if t_m else "Verified"
    return True, label


_HD_THUMB_CACHE = {}  # vkey -> (ts, signed_hd_url)
_EMBED_IMG_RE = re.compile(r'"image_url"\s*:\s*"([^"]+)"')


def _record_hd_thumb(vkey, url):
    u = str(url or "").strip()
    if not vkey or not u or not u.startswith("http"):
        return
    with _CACHE_LOCK:
        if len(_HD_THUMB_CACHE) > 800:
            oldest = sorted(_HD_THUMB_CACHE.items(), key=lambda kv: kv[1][0])[:250]
            for k, _ in oldest:
                _HD_THUMB_CACHE.pop(k, None)
        _HD_THUMB_CACHE[vkey] = (time.time(), u)


def _get_cached_hd_thumb(vkey):
    if not vkey:
        return ""
    with _CACHE_LOCK:
        ent = _HD_THUMB_CACHE.get(vkey)
        if not ent:
            return ""
        if time.time() - ent[0] > 7200:
            _HD_THUMB_CACHE.pop(vkey, None)
            return ""
        return ent[1]


def resolve_hd_thumbnails(vkeys):
    """Concurrently fetch signed 640x360 / 960x540 HD poster thumbnails for visible video cards via lightweight /embed/<vkey>."""
    clean_ids = []
    seen = set()
    for raw in vkeys or []:
        vk = re.sub(r"[^a-zA-Z0-9_-]", "", str(raw or "").strip())
        if vk and not vk.startswith("local-") and vk not in seen:
            seen.add(vk)
            clean_ids.append(vk)
        if len(clean_ids) >= 14:
            break

    out = {}
    missing = []
    for vk in clean_ids:
        hit = _get_cached_hd_thumb(vk)
        if hit:
            out[vk] = hit
        else:
            missing.append(vk)

    def _fetch_one(vk):
        try:
            e_html = http_get_text(f"https://www.pornhub.com/embed/{urllib.parse.quote(vk)}", timeout=7)
            m = _EMBED_IMG_RE.search(e_html)
            if m:
                hd_u = html_lib.unescape(m.group(1).replace("\\/", "/")).strip()
                if hd_u.startswith("http"):
                    _record_hd_thumb(vk, hd_u)
                    return vk, hd_u
        except Exception:
            pass
        return vk, ""

    if missing:
        with ThreadPoolExecutor(max_workers=min(6, len(missing))) as pool:
            for vk, hd_u in pool.map(_fetch_one, missing):
                if hd_u:
                    out[vk] = hd_u
    return {"ok": True, "thumbs": out}


def normalize_api_video(v, listing_hint=None):
    """Normalize a Pornhub Webmasters video object + optional HTML listing hints."""
    listing_hint = listing_hint or {}
    vid = str(v.get("video_id") or listing_hint.get("id") or "").strip()

    raw_title = v.get("title") or listing_hint.get("title") or "Untitled"
    title = html_lib.unescape(str(raw_title)).strip()

    duration = str(v.get("duration") or listing_hint.get("duration") or "0:00").strip()

    cached_hd = _get_cached_hd_thumb(vid)
    thumb = (
        cached_hd
        or listing_hint.get("thumb")
        or v.get("thumb")
        or v.get("default_thumb")
        or ""
    )
    thumb = html_lib.unescape(thumb).strip()

    try:
        rating_pct = float(v.get("rating") or listing_hint.get("rating_pct") or 0.0)
    except (TypeError, ValueError):
        rating_pct = 0.0

    try:
        ratings_count = int(v.get("ratings") or 0)
    except (TypeError, ValueError):
        ratings_count = 0

    likes = int(round(ratings_count * (rating_pct / 100.0))) if ratings_count > 0 else 0
    dislikes = max(0, ratings_count - likes) if ratings_count > 0 else 0

    try:
        views = int(v.get("views") or 0)
    except (TypeError, ValueError):
        views = 0
    if not views and listing_hint.get("views_text"):
        views = parse_compact_views(listing_hint["views_text"])

    stars = []
    for p in v.get("pornstars") or []:
        name = (p.get("pornstar_name") if isinstance(p, dict) else str(p)).strip()
        if name and name not in stars:
            stars.append(html_lib.unescape(name))

    tags = []
    for t in v.get("tags") or []:
        tname = (t.get("tag_name") if isinstance(t, dict) else str(t)).strip()
        if tname and tname not in tags:
            tags.append(html_lib.unescape(tname))

    categories = []
    for c in v.get("categories") or []:
        cname = (c.get("category") if isinstance(c, dict) else str(c)).strip()
        if cname and cname not in categories:
            categories.append(html_lib.unescape(cname))

    url = v.get("url") or (
        f"https://www.pornhub.com/view_video.php?viewkey={vid}"
        if vid
        else "https://www.pornhub.com"
    )

    return {
        "id": vid,
        "title": title,
        "thumbnail": thumb,
        "preview_video": listing_hint.get("preview_video") or "",
        "duration": duration,
        "duration_seconds": parse_duration_seconds(duration),
        "stars": stars,
        "star_links": listing_hint.get("star_links") or [],
        "uploader": listing_hint.get("uploader") or "",
        "uploader_path": listing_hint.get("uploader_path") or "",
        "uploader_avatar": listing_hint.get("uploader_avatar") or "",
        "uploader_verified": bool(listing_hint.get("uploader_verified")),
        "uploader_badge": listing_hint.get("uploader_badge") or "",
        "tags": tags,
        "categories": categories,
        "likes": likes,
        "dislikes": dislikes,
        "rating_percent": round(rating_pct, 1),
        "ratings_count": ratings_count,
        "views": views,
        "views_text": listing_hint.get("views_text") or "",
        "added": listing_hint.get("added") or "",
        "publish_date": v.get("publish_date") or "",
        "url": url,
    }


_LI_CARD_RE = re.compile(r'<li[^>]*data-video-vkey="([^"]+)"[^>]*>(.*?)</li>', re.S)
_THUMB_M_RE = re.compile(r'data-mediumthumb="([^"]+)"')
_IMG_SRC_RE = re.compile(r'<img[^>]+src="([^"]+)"')
_PREVIEW_RE = re.compile(r'data-mediabook="([^"]+)"')
_A_TITLE_RE = re.compile(r'<a[^>]+title="([^"]+)"')
_IMG_ALT_RE = re.compile(r'<img[^>]+alt="([^"]+)"')
_DUR_RE = re.compile(r'<var[^>]*class="[^"]*duration[^"]*"[^>]*>([^<]+)</var>')
_USER_WRAP_RE = re.compile(r'class="usernameWrap"[^>]*>(.*?)</div>', re.S)
_VIEWS_VAR_RE = re.compile(r'<span[^>]*class="views"[^>]*>.*?<var>([^<]+)</var>', re.S)
_ADDED_RE = re.compile(r'<var[^>]*class="added"[^>]*>([^<]+)</var>')
_RATING_VAL_RE = re.compile(r'<div[^>]*class="value"[^>]*>\s*(\d+)%\s*</div>')
_TAG_STRIP_RE = re.compile(r"<[^>]+>")
_HREF_RE = re.compile(r'href="([^"]+)"')


def extract_listing_items_from_ul(ul_html):
    """Parse <li> video cards inside any Pornhub listing <ul> using pre-compiled regexes."""
    items = []
    seen = set()
    for li_match in _LI_CARD_RE.finditer(ul_html):
        vkey, body = li_match.group(1).strip(), li_match.group(2)
        if not vkey or vkey in seen:
            continue
        seen.add(vkey)

        thumb_m = _THUMB_M_RE.search(body) or _IMG_SRC_RE.search(body)
        preview_m = _PREVIEW_RE.search(body)
        title_m = _A_TITLE_RE.search(body) or _IMG_ALT_RE.search(body)
        dur_m = _DUR_RE.search(body)
        user_m = _USER_WRAP_RE.search(body)
        views_m = _VIEWS_VAR_RE.search(body)
        added_m = _ADDED_RE.search(body)
        rating_m = _RATING_VAL_RE.search(body)

        uploader = ""
        uploader_path = ""
        uploader_verified = False
        uploader_badge = ""
        if user_m:
            u_inner = user_m.group(1)
            uploader = html_lib.unescape(_TAG_STRIP_RE.sub("", u_inner)).strip()
            href_m = _HREF_RE.search(u_inner)
            if href_m:
                uploader_path = sanitize_profile_path(href_m.group(1))
            uploader_verified, uploader_badge = extract_verified_badge(u_inner)

        items.append(
            {
                "id": vkey,
                "title": html_lib.unescape(title_m.group(1)).strip() if title_m else "",
                "thumb": html_lib.unescape(thumb_m.group(1)).strip() if thumb_m else "",
                "preview_video": html_lib.unescape(preview_m.group(1)).strip() if preview_m else "",
                "duration": dur_m.group(1).strip() if dur_m else "",
                "uploader": uploader,
                "uploader_path": uploader_path,
                "uploader_verified": uploader_verified,
                "uploader_badge": uploader_badge,
                "views_text": views_m.group(1).strip() if views_m else "",
                "added": added_m.group(1).strip() if added_m else "",
                "rating_pct": float(rating_m.group(1)) if rating_m else 0.0,
            }
        )
    return items


def parse_hottest_listing_html(page_html):
    """Extract country info and video listing items from Pornhub's ?o=ht HTML."""
    country = None
    m1 = re.search(r"<span>\s*Hottest in ([^<]+?)\s*</span>", page_html, re.I)
    if m1:
        country = html_lib.unescape(m1.group(1)).strip()
    if not country:
        m2 = re.search(r"Hottest Porn Videos in ([^<\n\r\"]+)", page_html, re.I)
        if m2:
            country = html_lib.unescape(m2.group(1)).strip()

    cc_match = re.search(r"round-flag-([a-z]{2})", page_html, re.I)
    country_code = cc_match.group(1).upper() if cc_match else ""

    ul_match = re.search(r'<ul[^>]*id="videoCategory"[^>]*>(.*?)</ul>', page_html, re.S)
    search_scope = ul_match.group(1) if ul_match else page_html

    return {
        "country": country or "Worldwide",
        "country_code": country_code,
        "items": extract_listing_items_from_ul(search_scope),
    }


def fetch_video_by_id_cached(vkey):
    ck = f"vid:{vkey}"
    cached = cache_get(ck, ttl=600)
    if cached is not None:
        return cached
    url = f"https://www.pornhub.com/webmasters/video_by_id?id={urllib.parse.quote(vkey)}"
    try:
        data = http_get_json(url, timeout=9)
        vid_obj = data.get("video")
        if vid_obj:
            cache_set(ck, vid_obj)
            return vid_obj
    except Exception:
        pass
    return {}


COUNTRY_NAMES = {
    "US": "United States",
    "GB": "United Kingdom",
    "DE": "Germany",
    "FR": "France",
    "JP": "Japan",
    "BR": "Brazil",
    "CA": "Canada",
    "AU": "Australia",
    "ES": "Spain",
    "IT": "Italy",
    "NL": "Netherlands",
    "PL": "Poland",
    "MX": "Mexico",
    "RU": "Russia",
    "EG": "Egypt",
}


def _swr_cache_dir():
    d = os.path.join(DOWNLOADS_DIR, ".cache")
    os.makedirs(d, exist_ok=True)
    return d


def _swr_hottest_path(cc_clean, page):
    safe_cc = re.sub(r"[^a-z0-9]", "", cc_clean or "auto") or "auto"
    return os.path.join(_swr_cache_dir(), f"hottest_{safe_cc}_p{int(page)}.json")


def _fetch_and_cache_hottest(cc_clean, page, ck):
    params = {"o": "ht", "page": str(page)}
    extra_headers = None
    if cc_clean:
        extra_headers = {"Cookie": f"accessAgeDisclaimerPH=1; overwriteCCVal={cc_clean}"}

    url = "https://www.pornhub.com/video?" + urllib.parse.urlencode(params)
    page_html = http_get_text(url, timeout=14, extra_headers=extra_headers)
    parsed = parse_hottest_listing_html(page_html)
    items = parsed["items"]

    videos = []
    for idx, hint in enumerate(items, start=1):
        api_v = cache_get(f"vid:{hint['id']}", ttl=600) or {}
        norm = normalize_api_video(api_v, listing_hint=hint)
        norm["rank"] = (page - 1) * max(len(items), 30) + idx
        videos.append(norm)

    if cc_clean == "world":
        country_name = "Worldwide"
        country_code = "WW"
    elif cc_clean:
        country_code = cc_clean.upper()
        country_name = COUNTRY_NAMES.get(country_code) or parsed["country"]
    else:
        country_name = parsed["country"]
        country_code = parsed["country_code"]

    result = {
        "mode": "hottest",
        "country": country_name,
        "country_code": country_code,
        "selected_cc": cc_clean,
        "page": page,
        "count": len(videos),
        "videos": videos,
        "swr_stale": False,
    }
    cache_set(ck, result)
    if page == 1 and videos and get_net_config().get("swr_feed_cache", True):
        try:
            sp = _swr_hottest_path(cc_clean, page)
            tmp = sp + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump({"saved_at": int(time.time()), "payload": result}, f, ensure_ascii=False)
            os.replace(tmp, sp)
        except Exception:
            pass
    return result


def get_hottest_videos(page=1, cc="", allow_swr=False, force_live=False):
    page = max(1, int(page))
    raw_cc = (cc or "").strip().lower()
    if raw_cc == "world":
        cc_clean = "world"
    else:
        cc_clean = re.sub(r"[^a-z]", "", raw_cc)[:2]

    ck = f"hottest:{cc_clean}:{page}"
    if not force_live:
        cached = cache_get(ck)
        if cached is not None:
            return cached

    if allow_swr and not force_live and page == 1 and get_net_config().get("swr_feed_cache", True):
        sp = _swr_hottest_path(cc_clean, page)
        if os.path.isfile(sp):
            try:
                with open(sp, "r", encoding="utf-8") as f:
                    disk_obj = json.load(f)
                saved_at = int(disk_obj.get("saved_at") or 0)
                payload = disk_obj.get("payload")
                if isinstance(payload, dict) and payload.get("videos") and (time.time() - saved_at < 86400 * 3):
                    threading.Thread(
                        target=lambda: _safe_bg_refresh_hottest(cc_clean, page, ck),
                        daemon=True,
                    ).start()
                    return {**payload, "swr_stale": True, "swr_age_sec": max(0, int(time.time() - saved_at))}
            except Exception:
                pass

    return _fetch_and_cache_hottest(cc_clean, page, ck)


def _safe_bg_refresh_hottest(cc_clean, page, ck):
    try:
        _fetch_and_cache_hottest(cc_clean, page, ck)
    except Exception:
        pass


def search_videos(query, ordering="relevant", period="alltime", page=1):
    page = max(1, int(page))
    q = (query or "").strip()

    order_map = {
        "relevant": "",
        "featured": "",
        "newest": "mr",
        "recent": "mr",
        "mostviewed": "mv",
        "rating": "tr",
        "longest": "lg",
    }
    if ordering not in order_map:
        ordering = "relevant"
    o_code = order_map[ordering]

    ck = f"search_v2:{q.lower()}:{ordering}:{period}:{page}"
    cached = cache_get(ck)
    if cached is not None:
        return cached

    vk_match = re.search(r"(?:viewkey=|/embed/)([a-zA-Z0-9]+)", q)
    if vk_match and page == 1:
        direct_vk = vk_match.group(1)
        api_v = fetch_video_by_id_cached(direct_vk)
        if api_v:
            norm = normalize_api_video(api_v)
            norm["rank"] = 1
            res = {
                "mode": "search",
                "query": q,
                "ordering": ordering,
                "page": 1,
                "count": 1,
                "related_searches": [],
                "videos": [norm],
            }
            cache_set(ck, res)
            return res

    params = {"search": q}
    if o_code:
        params["o"] = o_code
        if o_code in ("mv", "tr") and period in ("daily", "weekly", "monthly", "alltime"):
            t_map = {"daily": "t", "weekly": "w", "monthly": "m", "alltime": "a"}
            if period != "alltime":
                params["t"] = t_map[period]
    if page > 1:
        params["page"] = str(page)

    url = "https://www.pornhub.com/video/search?" + urllib.parse.urlencode(params)
    try:
        page_html = http_get_text(url, timeout=14)
    except urllib.error.HTTPError as exc:
        if exc.code == 404:
            return {
                "mode": "search",
                "query": q,
                "ordering": ordering,
                "page": page,
                "count": 0,
                "related_searches": [],
                "videos": [],
            }
        raise

    ul_match = re.search(
        r'<ul[^>]*id="videoSearchResult"[^>]*>(.*?)</ul>', page_html, re.S
    )
    items = extract_listing_items_from_ul(ul_match.group(1)) if ul_match else []

    videos = []
    for idx, hint in enumerate(items, start=1):
        api_v = cache_get(f"vid:{hint['id']}", ttl=600) or {}
        norm = normalize_api_video(api_v, listing_hint=hint)
        norm["rank"] = (page - 1) * max(len(items), 30) + idx
        videos.append(norm)

    rel_searches = []
    rel_sec = re.search(
        r'class="[^"]*relatedSearch[^"]*"[^>]*>(.*?)</ul>', page_html, re.S | re.I
    )
    if rel_sec:
        for rm in re.finditer(r"<a[^>]*>(.*?)</a>", rel_sec.group(1), re.S):
            term = html_lib.unescape(re.sub(r"<[^>]+>", "", rm.group(1))).strip()
            if term and term.lower() != q.lower() and term not in rel_searches:
                rel_searches.append(term)

    result = {
        "mode": "search",
        "query": q,
        "ordering": ordering,
        "period": period,
        "page": page,
        "count": len(videos),
        "related_searches": rel_searches[:12],
        "videos": videos,
    }
    cache_set(ck, result)
    return result


def get_search_autocomplete(query):
    q = (query or "").strip()
    if len(q) < 2:
        return {"queries": [], "performers": [], "channels": []}

    ck = f"ac:{q.lower()}"
    cached = cache_get(ck, ttl=300)
    if cached is not None:
        return cached

    now = time.time()
    if (
        not _AUTOCOMPLETE_SESSION["opener"]
        or not _AUTOCOMPLETE_SESSION["token"]
        or now - _AUTOCOMPLETE_SESSION["ts"] > 600
    ):
        op = make_opener()
        home_html = http_get_text("https://www.pornhub.com/", timeout=10, opener=op)
        tok_m = re.search(r'data-token="([^"]+)"', home_html) or re.search(
            r"token=([a-zA-Z0-9._-]+)", home_html
        )
        _AUTOCOMPLETE_SESSION["opener"] = op
        _AUTOCOMPLETE_SESSION["token"] = tok_m.group(1) if tok_m else ""
        _AUTOCOMPLETE_SESSION["ts"] = now

    params = {
        "q": q,
        "pornstars": "true",
        "token": _AUTOCOMPLETE_SESSION["token"],
        "alt": "0",
    }
    ac_url = "https://www.pornhub.com/api/v1/video/search_autocomplete?" + urllib.parse.urlencode(
        params
    )
    try:
        raw = http_get_json(
            ac_url,
            timeout=6,
            opener=_AUTOCOMPLETE_SESSION["opener"],
            extra_headers={
                "Referer": "https://www.pornhub.com/",
                "X-Requested-With": "XMLHttpRequest",
            },
        )
    except Exception:
        # Reset session once on failure
        _AUTOCOMPLETE_SESSION["ts"] = 0
        return {"queries": [], "performers": [], "channels": []}

    queries = [html_lib.unescape(str(x)) for x in (raw.get("queries") or [])[:8]]
    performers = []
    for kind_key, prefix, label in [
        ("pornstars", "/pornstar/", "Pornstar"),
        ("models", "/model/", "Model"),
        ("channels", "/channels/", "Channel"),
    ]:
        for item in (raw.get(kind_key) or [])[:4]:
            if isinstance(item, dict) and item.get("slug") and item.get("name"):
                performers.append(
                    {
                        "name": html_lib.unescape(str(item["name"])),
                        "path": f"{prefix}{item['slug']}",
                        "kind": label,
                        "rank": item.get("rank"),
                    }
                )

    res = {"queries": queries, "performers": performers[:8]}
    cache_set(ck, res)
    return res


def get_performer_profile(path="", name="", sort="newest", page=1):
    page = max(1, int(page))
    sort = sort if sort in ("newest", "mostviewed", "rating", "longest") else "newest"
    clean_path = sanitize_profile_path(path)

    candidates = []
    if clean_path:
        candidates.append(clean_path)
    elif name:
        slug = slugify_performer(name)
        if slug:
            candidates.extend(
                [f"/pornstar/{slug}", f"/model/{slug}", f"/channels/{slug}"]
            )

    if not candidates:
        raise ValueError("Missing performer path or name")

    ck = f"perf:{candidates[0]}:{sort}:{page}"
    cached = cache_get(ck, ttl=300)
    if cached is not None:
        return cached

    chosen_base = None
    page_html = None

    for base in candidates:
        is_channel = base.startswith("/channels/")
        if is_channel:
            ch_map = {"newest": "", "mostviewed": "vi", "rating": "ra", "longest": "lg"}
            o_val = ch_map.get(sort, "")
        else:
            ps_map = {"newest": "mr", "mostviewed": "mv", "rating": "tr", "longest": "lg"}
            o_val = ps_map.get(sort, "mr")

        q_params = {}
        if o_val:
            q_params["o"] = o_val
        if page > 1:
            q_params["page"] = str(page)

        q_str = ("?" + urllib.parse.urlencode(q_params)) if q_params else ""

        # Try /videos, /videos/public (for /users/), then base profile URL — keep going if page has 0 video cards
        sub_candidates = ["/videos" + q_str, "/videos/public" + q_str, q_str] if base.startswith("/users/") else ["/videos" + q_str, q_str]
        fallback_html = None
        for sub in sub_candidates:
            test_url = "https://www.pornhub.com" + base + sub
            try:
                html_try = http_get_text(test_url, timeout=12)
                if fallback_html is None:
                    fallback_html = html_try
                    chosen_base = base
                stripped_try = re.sub(
                    r'<ul[^>]*id="(?:headerMainMenu|hottestMenuSection|recommMenuSection|playListHeaderSection)"[^>]*>.*?</ul>',
                    "",
                    html_try,
                    flags=re.S,
                )
                if extract_listing_items_from_ul(stripped_try):
                    chosen_base = base
                    page_html = html_try
                    break
            except urllib.error.HTTPError as exc:
                if exc.code == 404:
                    continue
                raise
        if page_html:
            break
        if fallback_html and page_html is None:
            page_html = fallback_html

    if not page_html or not chosen_base:
        # Graceful fallback to keyword search if performer has no dedicated page
        fallback_q = name or clean_path.split("/")[-1].replace("-", " ")
        srch = search_videos(fallback_q, ordering="mostviewed" if sort == "mostviewed" else "relevant", page=page)
        return {
            "mode": "performer",
            "name": fallback_q.title(),
            "path": "",
            "kind": "Performer",
            "ph_url": f"https://www.pornhub.com/video/search?search={urllib.parse.quote(fallback_q)}",
            "stats": [],
            "sort": sort,
            "page": page,
            "count": srch["count"],
            "videos": srch["videos"],
        }

    # Parse Performer / Channel Title & Stats
    h1_m = re.search(r"<h1[^>]*>(.*?)</h1>", page_html, re.S)
    disp_name = (
        html_lib.unescape(re.sub(r"\s+", " ", re.sub(r"<[^>]+>", "", h1_m.group(1)))).strip()
        if h1_m
        else (name or chosen_base.split("/")[-1].replace("-", " ").title())
    )
    # Trim trailing "Porn Videos" if h1 says "Alex Adams Porn Videos"
    disp_name = re.sub(r"\s+(?:Porn\s+)?Videos.*$", "", disp_name, flags=re.I).strip()

    if chosen_base.startswith("/channels/"):
        kind = "Channel"
    elif chosen_base.startswith("/model/"):
        kind = "Model"
    elif chosen_base.startswith("/pornstar/"):
        kind = "Pornstar"
    else:
        kind = "Creator"

    # Parse Performer / Channel Avatar & Verified Badge
    av_m = (
        re.search(r'<img[^>]+id="getAvatar"[^>]+src="([^"]+)"', page_html, re.I)
        or re.search(r'<img[^>]+src="([^"]+)"[^>]+id="getAvatar"', page_html, re.I)
        or re.search(r'class="[^"]*previewAvatarPicture[^"]*"[^>]*>.*?<img[^>]+src="([^"]+)"', page_html, re.S | re.I)
    )
    perf_avatar = html_lib.unescape(av_m.group(1)).strip() if av_m else ""

    header_scope = page_html[h1_m.start() : h1_m.start() + 2000] if h1_m else page_html[:8000]
    perf_verified, perf_badge = extract_verified_badge(header_scope)

    stats = []
    for box_m in re.finditer(
        r'class="[^"]*infoPiece[^"]*"[^>]*>(.*?)</div>', page_html, re.S
    ):
        txt = html_lib.unescape(re.sub(r"\s+", " ", re.sub(r"<[^>]+>", " ", box_m.group(1)))).strip()
        if txt and len(txt) < 48 and txt not in stats:
            stats.append(txt)

    # Strip header/menu ULs before extracting profile video cards
    cleaned_html = re.sub(
        r'<ul[^>]*id="(?:headerMainMenu|hottestMenuSection|recommMenuSection|playListHeaderSection)"[^>]*>.*?</ul>',
        "",
        page_html,
        flags=re.S,
    )
    items = extract_listing_items_from_ul(cleaned_html)

    if not items and (disp_name or name):
        fallback_q = disp_name or name
        srch = search_videos(
            fallback_q,
            ordering="mostviewed" if sort == "mostviewed" else "newest",
            page=page,
        )
        res = {
            "mode": "performer",
            "name": disp_name or fallback_q,
            "path": chosen_base,
            "kind": kind,
            "avatar": perf_avatar,
            "verified": perf_verified,
            "badge_title": perf_badge,
            "ph_url": f"https://www.pornhub.com{chosen_base}",
            "stats": stats[:4],
            "sort": sort,
            "page": page,
            "count": srch["count"],
            "videos": srch["videos"],
        }
        cache_set(ck, res)
        return res

    videos = []
    for idx, hint in enumerate(items):
        if not hint.get("uploader"):
            hint["uploader"] = disp_name
            hint["uploader_path"] = chosen_base
            hint["uploader_verified"] = perf_verified
            hint["uploader_badge"] = perf_badge
        api_v = cache_get(f"vid:{hint['id']}", ttl=600) or {}
        norm = normalize_api_video(api_v, listing_hint=hint)
        norm["rank"] = (page - 1) * max(len(items), 36) + idx + 1
        videos.append(norm)

    res = {
        "mode": "performer",
        "name": disp_name,
        "path": chosen_base,
        "kind": kind,
        "avatar": perf_avatar,
        "verified": perf_verified,
        "badge_title": perf_badge,
        "ph_url": f"https://www.pornhub.com{chosen_base}",
        "stats": stats[:4],
        "sort": sort,
        "page": page,
        "count": len(videos),
        "videos": videos,
    }
    cache_set(ck, res)
    return res


def parse_action_tags_and_html(raw_tags, whtml):
    """Parse both flashvars actionTags and HTML actionTagList items."""
    chapters = []
    seen_sec = set()

    if raw_tags and isinstance(raw_tags, str):
        for part in raw_tags.split(","):
            part = part.strip()
            if ":" not in part:
                continue
            label, sec_str = part.rsplit(":", 1)
            try:
                sec = int(float(sec_str))
                if label.strip() and sec >= 0 and sec not in seen_sec:
                    seen_sec.add(sec)
                    chapters.append(
                        {"title": html_lib.unescape(label.strip()), "seconds": sec}
                    )
            except ValueError:
                continue

    for ul_m in re.finditer(r'<ul[^>]*actionTagList[^>]*>(.*?)</ul>', whtml, re.S):
        for li_m in re.finditer(r"<li[^>]*>(.*?)</li>", ul_m.group(1), re.S):
            li_body = li_m.group(1)
            sec_m = re.search(r"(?:seekTo|jumpTo|data-seconds=[\"']?)(\d+)", li_body)
            lbl_txt = html_lib.unescape(re.sub(r"<[^>]+>", " ", li_body)).strip()
            lbl_txt = re.sub(r"\b\d{1,2}:\d{2}(?::\d{2})?\b", "", lbl_txt).strip(" -·\t\n")
            if sec_m and lbl_txt:
                sec = int(sec_m.group(1))
                if sec not in seen_sec:
                    seen_sec.add(sec)
                    chapters.append({"title": lbl_txt, "seconds": sec})

    chapters.sort(key=lambda x: x["seconds"])
    return chapters


def compute_hotspot_peaks(hotspots, duration_seconds, max_peaks=4):
    """Identify prominent 'Most Replayed' local maxima from hotspots when chapters are absent."""
    if not hotspots or len(hotspots) < 10 or duration_seconds < 45:
        return []

    n = len(hotspots)
    # Smooth with a 3-point moving average and ignore first 6% (auto-start spike) & last 4%
    smoothed = []
    for i in range(n):
        lo = max(0, i - 1)
        hi = min(n, i + 2)
        smoothed.append(sum(hotspots[lo:hi]) / (hi - lo))

    start_idx = max(2, int(n * 0.06))
    end_idx = min(n - 2, int(n * 0.96))
    if start_idx >= end_idx:
        return []

    candidates = []
    for i in range(start_idx, end_idx):
        if smoothed[i] >= smoothed[i - 1] and smoothed[i] >= smoothed[i + 1]:
            candidates.append((smoothed[i], i))

    candidates.sort(reverse=True)
    min_gap_idx = max(3, int(n * 0.14))
    chosen_indices = []
    for _, idx in candidates:
        if all(abs(idx - c) >= min_gap_idx for c in chosen_indices):
            chosen_indices.append(idx)
            if len(chosen_indices) >= max_peaks:
                break

    chosen_indices.sort()
    peaks = []
    for rank_num, idx in enumerate(chosen_indices, start=1):
        sec = int(round((idx / max(1, n - 1)) * duration_seconds))
        peaks.append({"title": f"Peak #{rank_num}", "seconds": sec, "is_peak": True})
    return peaks


def _find_nested_reply_ranges(raw_html):
    """Find exact (start, end, parent_id) byte spans of all <div class="nestedBlock childrenOf..."> containers."""
    spans = []
    div_tag_re = re.compile(r"<(/?)div\b[^>]*>", re.I)
    for m in re.finditer(
        r'<div[^>]*class="[^"]*\b(?:nestedBlock|childrenOf[a-zA-Z0-9_-]+)[^"]*"[^>]*>',
        raw_html,
        re.I,
    ):
        start = m.start()
        if any(s <= start < e for s, e, _ in spans):
            continue
        pid_m = re.search(r"childrenOf([a-zA-Z0-9_-]+)", m.group(0))
        parent_id = pid_m.group(1) if pid_m else ""
        depth = 0
        end = len(raw_html)
        for tm in div_tag_re.finditer(raw_html, start):
            if tm.group(1) == "/":
                depth -= 1
                if depth == 0:
                    end = tm.end()
                    break
            else:
                depth += 1
        spans.append((start, end, parent_id))
    return spans


def parse_comments_from_html(raw_html):
    comments = []
    seen_ids = set()
    nested_ranges = _find_nested_reply_ranges(raw_html)

    for m in re.finditer(
        r'<div[^>]*class="([^"]*commentBlock[^"]*)"[^>]*>(.*?)(?=<div[^>]*class="[^"]*commentBlock\b|<div[^>]*class="[^"]*moreComments|$)',
        raw_html,
        re.S,
    ):
        cls_attr = m.group(1)
        block = m.group(2)
        pos = m.start()

        if "[[id]]" in cls_attr or "commentTag[[" in cls_attr:
            continue

        cid_m = re.search(r"commentTag([a-zA-Z0-9_-]+)", cls_attr)
        cid = cid_m.group(1) if cid_m else f"pos-{pos}"
        if cid in seen_ids:
            continue
        seen_ids.add(cid)

        user_m = re.search(r'class="[^"]*usernameLink[^"]*"[^>]*>([^<]+)<', block)
        if not user_m:
            user_m = re.search(r'<span[^>]*class="[^"]*username[^"]*"[^>]*>([^<]+)<', block)
        if not user_m:
            user_m = re.search(r'class="commentAvatarImg[^"]*"[^>]*alt="([^"]+)"', block)
        username = html_lib.unescape(user_m.group(1)).strip() if user_m else "Anonymous"
        if not username or username == "[[username]]":
            continue

        # Extract commenter avatar (PFP), verified checkmark, and optional creator profile path
        user_wrap_m = re.search(
            r'<div[^>]*class="[^"]*userWrap[^"]*"[^>]*>(.*?)<div[^>]*class="[^"]*commentMessage',
            block,
            re.S,
        )
        user_scope = user_wrap_m.group(1) if user_wrap_m else block[:1600]

        av_m = re.search(
            r'<img[^>]*class="[^"]*commentAvatarImg[^"]*"[^>]+(?:src|data-src)="([^"]+)"',
            user_scope,
            re.I,
        ) or re.search(
            r'<img[^>]+(?:src|data-src)="([^"]+)"[^>]*class="[^"]*commentAvatarImg[^"]*"',
            user_scope,
            re.I,
        )
        avatar = html_lib.unescape(av_m.group(1)).strip() if av_m else ""
        if "[[" in avatar:
            avatar = ""

        is_verified, badge_title = extract_verified_badge(user_scope)

        prof_m = re.search(r'href="(/(?:pornstar|model|channels)/[a-zA-Z0-9._-]+)"', user_scope)
        profile_path = sanitize_profile_path(prof_m.group(1)) if prof_m else ""

        date_m = re.search(r'<div[^>]*class="date"[^>]*>\s*([^<]+?)\s*</div>', block)
        date_str = html_lib.unescape(date_m.group(1)).strip() if date_m else ""

        msg_m = re.search(
            r'<div[^>]*class="commentMessage"[^>]*>\s*<span>(.*?)</span>', block, re.S
        )
        if not msg_m:
            continue
        msg_raw = msg_m.group(1)
        msg_raw = re.sub(r"<br\s*/?>", "\n", msg_raw, flags=re.I)
        msg_clean = html_lib.unescape(re.sub(r"<[^>]+>", "", msg_raw)).strip()
        if not msg_clean:
            continue

        up_m = re.search(r'thumbsUpVote[^"]*"[^>]*>\s*([+-]?\d+)\s*<', block)
        upvotes = int(up_m.group(1)) if up_m else 0

        down_m = re.search(r'thumbsDownVote[^"]*"[^>]*>\s*([+-]?\d+)\s*<', block)
        downvotes = int(down_m.group(1)) if down_m else None

        parent_id = ""
        in_nested = False
        for n_start, n_end, n_pid in nested_ranges:
            if n_start <= pos < n_end:
                in_nested = True
                parent_id = n_pid
                break

        is_reply = (
            in_nested
            or "reply" in cls_attr.lower()
            or "closestComment" not in cls_attr
        )

        comments.append(
            {
                "id": cid,
                "username": username,
                "avatar": avatar,
                "verified": is_verified,
                "badge_title": badge_title,
                "profile_path": profile_path,
                "date": date_str,
                "text": msg_clean,
                "upvotes": upvotes,
                "downvotes": downvotes,
                "is_reply": is_reply,
                "parent_id": parent_id,
            }
        )

    return comments


def get_video_watch_details(vkey, force_refresh=False):
    vkey = (vkey or "").strip()
    if not vkey:
        raise ValueError("Missing video id")

    ck = f"watch:{vkey}"
    if force_refresh:
        _CACHE.pop(ck, None)
        _M3U8_CACHE.clear()
    else:
        cached = cache_get(ck, ttl=600)
        if cached is not None:
            return cached

    opener = make_opener()
    watch_url = f"https://www.pornhub.com/view_video.php?viewkey={urllib.parse.quote(vkey)}"
    whtml = http_get_text(watch_url, timeout=14, opener=opener)
    api_v = cache_get(f"vid:{vkey}", ttl=600) or {}

    # O(1) flashvars JSON decode (~0.3ms vs regex backtracking across 600 KB HTML)
    fv = {}
    fv_idx = whtml.find("var flashvars_")
    if fv_idx == -1:
        fv_idx = whtml.find("flashvars_")
    if fv_idx != -1:
        eq_idx = whtml.find("=", fv_idx)
        brace_idx = whtml.find("{", eq_idx) if eq_idx != -1 else -1
        if brace_idx != -1:
            try:
                fv, _ = json.JSONDecoder().raw_decode(whtml, brace_idx)
            except Exception:
                fv = {}
    if not fv:
        fv_match = re.search(r"flashvars_\d+\s*=\s*(\{.*?\});", whtml, re.S)
        if fv_match:
            try:
                fv = json.loads(fv_match.group(1))
            except Exception:
                fv = {}

    up_a = (
        re.search(
            r'<a[^>]*href="([^"]+)"[^>]*data-event="video_underplayer"[^>]*data-label="(?:channel|model|pornstar|user)"[^>]*>([^<]+)</a>',
            whtml,
        )
        or re.search(
            r'<a[^>]*data-event="video_underplayer"[^>]*href="([^"]+)"[^>]*class="[^"]*bolded[^"]*"[^>]*>([^<]+)</a>',
            whtml,
        )
        or re.search(
            r'<a[^>]*href="([^"]+)"[^>]*data-event="video_underplayer"[^>]*class="[^"]*bolded[^"]*"[^>]*>([^<]+)</a>',
            whtml,
        )
        or re.search(
            r'class="userInfoBlock"[^>]*>.*?<a[^>]+href="([^"]+)"[^>]*>([^<]+)</a>',
            whtml,
            re.S,
        )
    )
    uploader = html_lib.unescape(up_a.group(2)).strip() if up_a else ""
    uploader_path = sanitize_profile_path(up_a.group(1)) if up_a else ""
    if not uploader_path:
        av_m = re.search(r'<a[^>]+href="([^"]+)"[^>]*class="[^"]*userAvatarLink', whtml)
        if av_m:
            uploader_path = sanitize_profile_path(av_m.group(1))

    # Extract uploader PFP & verified badge from watch page userInfoBlock
    uinfo_m = re.search(
        r'class="[^"]*userInfoBlock[^"]*"[^>]*>(.*?)<div[^>]*class="[^"]*userActions',
        whtml,
        re.S,
    )
    uinfo_html = uinfo_m.group(1) if uinfo_m else ""
    uav_m = re.search(
        r'class="[^"]*userAvatar[^"]*"[^>]*>.*?<img[^>]+(?:src|data-src)="([^"]+)"',
        uinfo_html or whtml[:60000],
        re.S | re.I,
    )
    uploader_avatar = html_lib.unescape(uav_m.group(1)).strip() if uav_m else ""
    uploader_verified, uploader_badge = extract_verified_badge(uinfo_html)

    # Extract exact star profile paths from watch page pornstarsWrapper
    star_links = []
    seen_spaths = set()
    ps_wrap = re.search(r'class="[^"]*pornstarsWrapper[^"]*"[^>]*>(.*?)</div>', whtml, re.S)
    if ps_wrap:
        for sm in re.finditer(r'<a[^>]+href="([^"]+)"[^>]*>(.*?)</a>', ps_wrap.group(1), re.S):
            sp = sanitize_profile_path(sm.group(1))
            sname = html_lib.unescape(re.sub(r"<[^>]+>", "", sm.group(2))).strip()
            if sp and sname and sp not in seen_spaths:
                seen_spaths.add(sp)
                s_ver, s_badge = extract_verified_badge(sm.group(2))
                star_links.append({
                    "name": sname,
                    "path": sp,
                    "verified": s_ver or sp.startswith("/pornstar/"),
                    "badge_title": s_badge or ("Verified Pornstar" if sp.startswith("/pornstar/") else ""),
                })

    hint = {
        "id": vkey,
        "title": fv.get("video_title") or "",
        "thumb": fv.get("image_url") or "",
        "duration": "",
        "uploader": uploader,
        "uploader_path": uploader_path,
        "uploader_avatar": uploader_avatar,
        "uploader_verified": uploader_verified,
        "uploader_badge": uploader_badge,
        "star_links": star_links,
    }
    if fv.get("video_duration") and not api_v.get("duration"):
        secs = int(fv["video_duration"])
        m, s = divmod(secs, 60)
        h, m = divmod(m, 60)
        hint["duration"] = f"{h}:{m:02d}:{s:02d}" if h else f"{m}:{s:02d}"

    video_info = normalize_api_video(api_v, listing_hint=hint)
    video_info["poster"] = fv.get("image_url") or video_info["thumbnail"]
    if video_info["poster"]:
        _record_hd_thumb(vkey, video_info["poster"])

    # Fallback HTML extraction for tags, categories, views & votes if Webmasters API timed out
    if not video_info["categories"]:
        cat_wrap = re.search(r'class="[^"]*categoriesWrapper[^"]*"[^>]*>(.*?)</div>', whtml, re.S)
        if cat_wrap:
            for cm in re.finditer(r"<a[^>]*>([^<]+)</a>", cat_wrap.group(1)):
                ct = html_lib.unescape(cm.group(1)).strip()
                if ct and ct.lower() != "suggest" and not ct.startswith("+") and ct not in video_info["categories"]:
                    video_info["categories"].append(ct)
    if not video_info["tags"]:
        tag_wrap = re.search(r'class="[^"]*tagsWrapper[^"]*"[^>]*>(.*?)</div>', whtml, re.S)
        if tag_wrap:
            for tm in re.finditer(r"<a[^>]*>([^<]+)</a>", tag_wrap.group(1)):
                tt = html_lib.unescape(tm.group(1)).strip()
                if tt and tt.lower() != "suggest" and not tt.startswith("+") and tt not in video_info["tags"]:
                    video_info["tags"].append(tt)
    if not video_info["views"]:
        vw_m = re.search(r'class="count"[^>]*>([\d,.]+[KMB]?)\s*</span>', whtml, re.I)
        if vw_m:
            video_info["views_text"] = vw_m.group(1).strip()
            video_info["views"] = parse_compact_views(video_info["views_text"])
    if not video_info["stars"] and star_links:
        video_info["stars"] = [s["name"] for s in star_links]
    if not video_info["likes"] and not video_info["rating_percent"]:
        up_m = re.search(r'class="[^"]*votesUp[^"]*"[^>]*data-rating="(\d+)"', whtml) or re.search(
            r'class="[^"]*votesUp[^"]*"[^>]*>([\d,.]+[KMB]?)<', whtml
        )
        dn_m = re.search(r'class="[^"]*votesDown[^"]*"[^>]*data-rating="(\d+)"', whtml) or re.search(
            r'class="[^"]*votesDown[^"]*"[^>]*>([\d,.]+[KMB]?)<', whtml
        )
        pct_m = re.search(r'class="percent"[^>]*>\s*(\d+)%\s*</span>', whtml)
        if up_m:
            video_info["likes"] = parse_compact_views(up_m.group(1))
        if dn_m:
            video_info["dislikes"] = parse_compact_views(dn_m.group(1))
        if pct_m:
            video_info["rating_percent"] = float(pct_m.group(1))
        elif video_info["likes"] + video_info["dislikes"] > 0:
            tot_v = video_info["likes"] + video_info["dislikes"]
            video_info["rating_percent"] = round((video_info["likes"] * 100.0) / tot_v, 1)

    hls_streams = []
    hls_master_fallbacks = []
    mp4_streams = []
    raw_mp4_map = {}
    raw_hls_map = {}
    remote_media_urls = []

    def _record_hls(q_int, u):
        if q_int > 0 and u:
            raw_hls_map.setdefault(q_int, u)
            hls_streams.append(
                {
                    "quality": q_int,
                    "label": f"{q_int}p" + (" HD" if q_int >= 720 else ""),
                    "url": f"/api/hls?url={urllib.parse.quote(u, safe='')}",
                }
            )

    def _record_mp4(q_int, u):
        if q_int > 0 and u:
            raw_mp4_map.setdefault(q_int, u)
            mp4_streams.append(
                {
                    "quality": q_int,
                    "label": f"{q_int}p" + (" HD" if q_int >= 720 else ""),
                    "url": f"/api/stream?url={urllib.parse.quote(u, safe='')}",
                    "raw_url": u,
                }
            )

    for md in fv.get("mediaDefinitions") or []:
        fmt = md.get("format")
        vurl = md.get("videoUrl")
        if not vurl or not isinstance(vurl, str):
            continue
        if md.get("remote") or "get_media" in vurl:
            if vurl not in remote_media_urls:
                remote_media_urls.append(vurl)
            continue
        q_raw = md.get("quality")
        if fmt == "hls":
            if isinstance(q_raw, (str, int)):
                try:
                    _record_hls(int(q_raw), vurl)
                except ValueError:
                    pass
            elif isinstance(q_raw, list):
                valid_qs = [int(x) for x in q_raw if str(x).isdigit()]
                best_q = max(valid_qs) if valid_qs else 720
                hls_master_fallbacks.append((best_q, vurl))
        elif fmt == "mp4" and isinstance(q_raw, (str, int)):
            try:
                _record_mp4(int(q_raw), vurl)
            except ValueError:
                pass

    for rm_url in remote_media_urls:
        for attempt in range(2):
            try:
                rm_list = http_get_json(
                    rm_url,
                    timeout=9,
                    opener=opener,
                    extra_headers={
                        "Referer": watch_url,
                        "Accept": "application/json, text/javascript, */*; q=0.01",
                        "X-Requested-With": "XMLHttpRequest",
                    },
                )
                got_any = False
                for item in rm_list or []:
                    iu = item.get("videoUrl")
                    if not iu or not isinstance(iu, str):
                        continue
                    iq_raw = item.get("quality") or item.get("height") or 0
                    if isinstance(iq_raw, list):
                        vqs = [int(x) for x in iq_raw if str(x).isdigit()]
                        iq = max(vqs) if vqs else 0
                    else:
                        try:
                            iq = int(iq_raw)
                        except (TypeError, ValueError):
                            iq = 0
                    if item.get("format") == "mp4" and iq > 0:
                        _record_mp4(iq, iu)
                        got_any = True
                    elif item.get("format") == "hls" and iq > 0:
                        _record_hls(iq, iu)
                        got_any = True
                if got_any:
                    break
            except Exception:
                time.sleep(0.25)

    if not hls_streams and hls_master_fallbacks:
        for bq, bu in hls_master_fallbacks:
            _record_hls(bq, bu)

    seen_hls = set()
    dedup_hls = []
    for s in sorted(hls_streams, key=lambda x: x["quality"], reverse=True):
        if s["quality"] not in seen_hls:
            seen_hls.add(s["quality"])
            dedup_hls.append(s)

    seen_mp4 = set()
    dedup_mp4 = []
    for s in sorted(mp4_streams, key=lambda x: x["quality"], reverse=True):
        if s["quality"] not in seen_mp4:
            seen_mp4.add(s["quality"])
            dedup_mp4.append(s)

    preview_scrub_url = dedup_mp4[-1]["url"] if dedup_mp4 else ""

    # Universal Download Options: prefer direct MP4s, seamlessly fall back to HLS renditions if MP4s weren't provided
    if dedup_mp4:
        download_options = [
            {"quality": x["quality"], "label": x["label"], "url": x["url"], "is_hls": False}
            for x in dedup_mp4
        ]
    else:
        download_options = [
            {"quality": x["quality"], "label": x["label"], "url": "", "is_hls": True}
            for x in dedup_hls
        ]

    raw_hotspots = fv.get("hotspots") or []
    hotspots = []
    for h in raw_hotspots:
        try:
            hotspots.append(int(h))
        except (TypeError, ValueError):
            pass

    dur_secs = video_info["duration_seconds"] or int(fv.get("video_duration") or 0)
    chapters = parse_action_tags_and_html(fv.get("actionTags") or "", whtml)
    peak_moments = compute_hotspot_peaks(hotspots, dur_secs) if not chapters else []

    rel_ul = re.search(r'<ul[^>]*id="relatedVideosListing"[^>]*>(.*?)</ul>', whtml, re.S)
    rec_ul = re.search(r'<ul[^>]*id="recommendedVideosListing"[^>]*>(.*?)</ul>', whtml, re.S)

    rel_hints = extract_listing_items_from_ul(rel_ul.group(1)) if rel_ul else []
    rec_hints = extract_listing_items_from_ul(rec_ul.group(1)) if rec_ul else []

    related_videos = [
        normalize_api_video(cache_get(f"vid:{hint_item['id']}", ttl=600) or {}, listing_hint=hint_item)
        for hint_item in rel_hints
    ]

    recommended_videos = [
        normalize_api_video(cache_get(f"vid:{hint_item['id']}", ttl=600) or {}, listing_hint=hint_item)
        for hint_item in rec_hints[:20]
    ]

    total_cmt_m = re.search(r"All Comments\s*<span>\((\d+)\)</span>", whtml, re.I)
    total_comments = int(total_cmt_m.group(1)) if total_cmt_m else 0
    comments = parse_comments_from_html(whtml)
    if not total_comments:
        total_comments = len(comments)

    tok_m = re.search(r'/comment/show\?id=(\d+)[^"\']*?[&;]token=([^"\'&\s]+)', whtml)
    can_sort_comments = False
    if tok_m:
        numeric_id, comment_token = tok_m.group(1), html_lib.unescape(tok_m.group(2))
        _set_watch_session(
            vkey,
            {
                "ts": time.time(),
                "opener": opener,
                "numeric_id": numeric_id,
                "token": comment_token,
                "watch_url": watch_url,
            },
        )
        can_sort_comments = True

    # Extract flashvars.thumbs sprite-sheet timeline for instant 0ms canvas hover scrubbing
    thumbs_timeline = None
    fv_thumbs = fv.get("thumbs")
    if isinstance(fv_thumbs, dict) and fv_thumbs.get("urlPattern"):
        up = str(fv_thumbs.get("urlPattern") or "").strip()
        if up and is_allowed_media_host(up.replace("{0}", "0").replace("S{0}", "S0")):
            thumbs_timeline = {
                "url_pattern": up,
                "sampling": max(1, _safe_int(fv_thumbs.get("samplingFrequency"), 5, 1, 120)),
                "thumb_w": _safe_int(fv_thumbs.get("thumbWidth"), 160, 40, 640),
                "thumb_h": _safe_int(fv_thumbs.get("thumbHeight"), 90, 30, 360),
                "cols": 5,
                "rows": 5,
            }

    cc_path = fv.get("closedCaptionsFile") or ""
    result = {
        "_cc_path": cc_path if isinstance(cc_path, str) else "",
        "subtitles": {
            "ph_available": bool(cc_path),
            "ai_available": (not IS_ANDROID) and ai_tools_ready(),
        },
        "video": video_info,
        "streams": {
            "hls": dedup_hls,
            "mp4": [{"quality": x["quality"], "label": x["label"], "url": x["url"]} for x in dedup_mp4],
            "download_options": download_options,
            "_raw_mp4_map": raw_mp4_map,
            "_raw_hls_map": raw_hls_map,
            "scrub_preview_mp4": preview_scrub_url,
            "thumbs_timeline": thumbs_timeline,
            "embed_url": f"https://www.pornhub.com/embed/{urllib.parse.quote(vkey)}",
        },
        "hotspots": hotspots,
        "chapters": chapters,
        "peak_moments": peak_moments,
        "related_videos": related_videos,
        "recommended_videos": recommended_videos,
        "comments": {
            "total": total_comments,
            "can_sort": can_sort_comments,
            "downvotes_public": False,
            "items": comments,
        },
    }
    # Never cache broken empty stream results; use shorter cache if remote MP4 endpoint transiently failed
    if dedup_hls or dedup_mp4:
        if remote_media_urls and not dedup_mp4:
            with _CACHE_LOCK:
                _CACHE[ck] = (time.time() - 570, result)  # expire in 30s so MP4s can retry soon
        else:
            cache_set(ck, result)
    # Pre-warm top HLS .m3u8 manifest in background so hls.js hits RAM (<1ms) immediately on play
    if raw_hls_map:
        top_q = max(raw_hls_map.keys())
        top_m3u8 = raw_hls_map[top_q]
        threading.Thread(target=_prewarm_hls_manifest, args=(top_m3u8,), daemon=True).start()
    return result


def get_video_comments(vkey, popular=1, page=1):
    vkey = (vkey or "").strip()
    popular = 1 if str(popular) in ("1", "true", "True") else 0
    page = max(1, _safe_int(page, 1, 1))

    ck = f"cmts:{vkey}:{popular}:{page}"
    cached = cache_get(ck, ttl=180)
    if cached is not None:
        return cached

    sess = _get_watch_session(vkey)
    if not sess or time.time() - sess["ts"] > 900:
        with _CACHE_LOCK:
            _CACHE.pop(f"watch:{vkey}", None)
        get_video_watch_details(vkey)
        sess = _get_watch_session(vkey)

    if not sess:
        return {"items": [], "popular": popular, "page": page}

    params = {
        "id": sess["numeric_id"],
        "popular": str(popular),
        "page": str(page),
        "what": "video",
        "token": sess["token"],
    }
    curl = "https://www.pornhub.com/comment/show?" + urllib.parse.urlencode(params)
    body = http_get_text(
        curl,
        timeout=10,
        opener=sess["opener"],
        extra_headers={
            "Referer": sess["watch_url"],
            "X-Requested-With": "XMLHttpRequest",
        },
    )
    items = parse_comments_from_html(body)
    res = {"items": items, "popular": popular, "page": page}
    cache_set(ck, res)
    return res


# ============================================================================
# TURBO MULTI-THREADED DOWNLOADER & OFFLINE LIBRARY
# ============================================================================
def ensure_downloads_dir():
    os.makedirs(DOWNLOADS_DIR, exist_ok=True)


def _thumbs_dir():
    d = os.path.join(DOWNLOADS_DIR, ".thumbs")
    os.makedirs(d, exist_ok=True)
    return d


def _staging_dir():
    d = os.path.join(DOWNLOADS_DIR, ".staging")
    os.makedirs(d, exist_ok=True)
    return d


def _thumb_filename_for_video(video_filename):
    h = hashlib.sha1((video_filename or "").encode("utf-8", "ignore")).hexdigest()[:16]
    return f"th_{h}.jpg"


def _salvage_broken_json_entries(raw_text):
    """Best-effort recovery of video entry dicts from manually edited / broken downloads_index.json."""
    if not raw_text or not raw_text.strip():
        return []

    s = raw_text.lstrip("\ufeff")
    # Strip standalone // comment lines and /* ... */ block comments
    s = re.sub(r"/\*.*?\*/", "", s, flags=re.S)
    s = re.sub(r"(?m)^\s*//.*$", "", s)
    # Normalize curly quotes if user edited in WordPad / Notes
    s = s.replace("\u201c", '"').replace("\u201d", '"')
    # Fix invalid backslash escapes (e.g. unescaped Windows paths C:\Users\...)
    s = re.sub(r'\\(?!(?:["\\/bfnrt]|u[0-9a-fA-F]{4}))', r"\\\\", s)
    # Fix trailing commas before } or ] and missing commas between adjacent objects } {
    s = re.sub(r",\s*([}\]])", r"\1", s)
    s = re.sub(r"\}\s*\{", "},{", s)

    dec = json.JSONDecoder(strict=False)
    try:
        parsed = dec.decode(s.strip())
        if isinstance(parsed, list):
            return [x for x in parsed if isinstance(x, dict)]
        if isinstance(parsed, dict):
            if isinstance(parsed.get("files"), list):
                return [x for x in parsed["files"] if isinstance(x, dict)]
            return [parsed]
    except Exception:
        pass

    # Object-by-object scanner for truncated arrays, missing brackets, or mid-file syntax errors
    recovered = []
    idx = 0
    n = len(s)
    while idx < n:
        brace = s.find("{", idx)
        if brace == -1:
            break
        try:
            obj, end_idx = dec.raw_decode(s, brace)
            if isinstance(obj, dict) and any(k in obj for k in ("filename", "id", "title", "thumbnail")):
                recovered.append(obj)
                idx = max(brace + 1, end_idx)
                continue
        except Exception:
            # Try isolating balanced { ... } block and cleaning inside it
            depth = 0
            in_str = False
            esc_next = False
            end_pos = -1
            for j in range(brace, n):
                ch = s[j]
                if in_str:
                    if esc_next:
                        esc_next = False
                    elif ch == "\\":
                        esc_next = True
                    elif ch == '"':
                        in_str = False
                else:
                    if ch == '"':
                        in_str = True
                    elif ch == "{":
                        depth += 1
                    elif ch == "}":
                        depth -= 1
                        if depth == 0:
                            end_pos = j + 1
                            break
            if end_pos > brace:
                frag = s[brace:end_pos]
                frag = re.sub(r",\s*([}\]])", r"\1", frag)
                try:
                    obj = dec.decode(frag)
                    if isinstance(obj, dict) and any(k in obj for k in ("filename", "id", "title", "thumbnail")):
                        recovered.append(obj)
                        idx = end_pos
                        continue
                except Exception:
                    pass
        idx = brace + 1

    return recovered


def inspect_downloads_index_raw():
    """Inspect downloads_index.json strictly and report validity, exact syntax error, and salvageable entries."""
    ensure_downloads_dir()
    if not os.path.exists(DOWNLOADS_INDEX_PATH):
        return {"exists": False, "valid": True, "error": "", "entries": [], "salvaged": []}
    try:
        with open(DOWNLOADS_INDEX_PATH, "r", encoding="utf-8-sig") as f:
            raw = f.read()
    except Exception as exc:
        return {"exists": True, "valid": False, "error": str(exc), "entries": [], "salvaged": []}

    if not raw.strip():
        return {"exists": True, "valid": False, "error": "downloads_index.json is empty (0 bytes)", "entries": [], "salvaged": []}

    try:
        data = json.loads(raw)
        if isinstance(data, list):
            clean_list = [x for x in data if isinstance(x, dict)]
            return {"exists": True, "valid": True, "error": "", "entries": clean_list, "salvaged": clean_list}
        return {
            "exists": True,
            "valid": False,
            "error": "Root JSON value must be a list [...]",
            "entries": [],
            "salvaged": _salvage_broken_json_entries(raw),
        }
    except Exception as exc:
        salvaged = _salvage_broken_json_entries(raw)
        return {
            "exists": True,
            "valid": False,
            "error": str(exc),
            "entries": [],
            "salvaged": salvaged,
        }


def load_downloads_index():
    info = inspect_downloads_index_raw()
    if info["valid"]:
        return info["entries"]
    return info["salvaged"]


def save_downloads_index(entries):
    ensure_downloads_dir()
    tmp_p = DOWNLOADS_INDEX_PATH + ".tmp"
    with open(tmp_p, "w", encoding="utf-8") as f:
        json.dump(entries, f, ensure_ascii=False, indent=2)
    os.replace(tmp_p, DOWNLOADS_INDEX_PATH)


def list_downloads_and_jobs():
    ensure_downloads_dir()
    with _DOWNLOAD_LOCK:
        idx_info = inspect_downloads_index_raw()
        index_entries = idx_info["entries"] if idx_info["valid"] else idx_info["salvaged"]
        by_file = {e.get("filename"): e for e in index_entries if e.get("filename")}
        by_file_lower = {str(k).lower(): v for k, v in by_file.items() if k}

        completed = []
        for fname in sorted(os.listdir(DOWNLOADS_DIR)):
            if not fname.lower().endswith(".mp4"):
                continue
            fpath = os.path.join(DOWNLOADS_DIR, fname)
            if not os.path.isfile(fpath):
                continue
            st = os.stat(fpath)
            meta = by_file.get(fname) or by_file_lower.get(fname.lower()) or {}
            completed.append(
                {
                    "filename": fname,
                    "id": meta.get("id") or f"local-{fname}",
                    "title": meta.get("title") or os.path.splitext(fname)[0],
                    "quality": meta.get("quality") or 0,
                    "duration": meta.get("duration") or "",
                    "thumbnail": meta.get("thumbnail") or "",
                    "uploader": meta.get("uploader") or "Offline Library",
                    "uploader_path": meta.get("uploader_path") or "",
                    "stars": meta.get("stars") or [],
                    "tags": meta.get("tags") or [],
                    "size_bytes": st.st_size,
                    "completed_at": meta.get("completed_at") or int(st.st_mtime),
                    "progress_sec": int(meta.get("progress_sec") or 0),
                    "duration_seconds": int(meta.get("duration_seconds") or 0),
                    "has_index_meta": bool(meta),
                    "local_stream_url": f"/api/local_video?file={urllib.parse.quote(fname, safe='')}",
                }
            )

        completed.sort(key=lambda x: x["completed_at"], reverse=True)
        jobs = [
            {k: v for k, v in j.items() if not k.startswith("_")}
            for j in _DOWNLOAD_JOBS.values()
        ]
        jobs.sort(key=lambda x: x["started_at"], reverse=True)

    return {
        "jobs": jobs,
        "files": completed,
        "folder": DOWNLOADS_DIR,
        "index_valid": idx_info["valid"],
        "index_error": idx_info["error"],
    }


def update_offline_video_progress(filename, progress_sec, duration_seconds=0):
    safe = os.path.basename(str(filename or "").strip())
    if not safe:
        raise ValueError("Missing filename")
    fpath = os.path.join(DOWNLOADS_DIR, safe)
    if not os.path.isfile(fpath):
        return {"ok": False, "error": "File not found"}
    p_sec = max(0, _safe_int(progress_sec, 0, 0))
    d_sec = max(0, _safe_int(duration_seconds, 0, 0))
    with _DOWNLOAD_LOCK:
        entries = load_downloads_index()
        found = False
        for ent in entries:
            if ent.get("filename") == safe or str(ent.get("filename") or "").lower() == safe.lower():
                ent["progress_sec"] = p_sec
                if d_sec > 0:
                    ent["duration_seconds"] = d_sec
                found = True
                break
        if not found:
            entries.insert(
                0,
                {
                    "filename": safe,
                    "id": f"local-{safe}",
                    "title": os.path.splitext(safe)[0],
                    "quality": 0,
                    "duration": "",
                    "duration_seconds": d_sec,
                    "progress_sec": p_sec,
                    "thumbnail": "",
                    "uploader": "Offline Library",
                    "uploader_path": "",
                    "stars": [],
                    "tags": [],
                    "size_bytes": os.path.getsize(fpath),
                    "completed_at": int(os.path.getmtime(fpath)),
                },
            )
        save_downloads_index(entries)
    return {"ok": True, "filename": safe, "progress_sec": p_sec}


def _pump_download_queue():
    """Launch queued Turbo Download jobs up to MAX_ACTIVE_DOWNLOADS concurrency."""
    to_launch = []
    with _DOWNLOAD_LOCK:
        active_cnt = sum(
            1 for j in _DOWNLOAD_JOBS.values() if j.get("status") in ("starting", "downloading")
        )
        if active_cnt >= MAX_ACTIVE_DOWNLOADS:
            return
        queued = sorted(
            [j for j in _DOWNLOAD_JOBS.values() if j.get("status") == "queued" and not j.get("_cancel")],
            key=lambda x: x.get("started_at", 0),
        )
        for qj in queued:
            if active_cnt >= MAX_ACTIVE_DOWNLOADS:
                break
            qj["status"] = "starting"
            active_cnt += 1
            to_launch.append(qj)

    for qj in to_launch:
        worker_fn = qj["_worker_fn"]
        t = threading.Thread(
            target=worker_fn,
            args=qj["_worker_args"],
            daemon=True,
        )
        t.start()


def start_turbo_download(payload):
    vid = str(payload.get("id") or "").strip()
    req_q = _safe_int(payload.get("quality"), 0, 0)
    if not vid:
        raise ValueError("Missing video id")

    # Fetch fresh signed MP4/HLS URLs
    with _CACHE_LOCK:
        _CACHE.pop(f"watch:{vid}", None)
    w = get_video_watch_details(vid, force_refresh=True)
    vinfo = w["video"]
    raw_map = w["streams"].get("_raw_mp4_map") or {}
    raw_hls = w["streams"].get("_raw_hls_map") or {}
    if not raw_map and not raw_hls:
        raise RuntimeError("No downloadable stream found for this video")

    use_hls_dl = not bool(raw_map)
    src_map = raw_hls if use_hls_dl else raw_map
    if req_q in src_map:
        chosen_q = req_q
    else:
        below = [q for q in src_map.keys() if q <= (req_q or 1080)]
        chosen_q = max(below) if below else max(src_map.keys())
    cdn_url = src_map[chosen_q]

    ensure_downloads_dir()
    safe_title = re.sub(r'[<>:"/\\|?*\x00-\x1f]', "_", vinfo["title"]).strip(" .")[:85] or vid
    filename = f"{safe_title} ({chosen_q}p).mp4"
    final_path = os.path.join(DOWNLOADS_DIR, filename)

    # Check duplicate AFTER resolving chosen_q and filename so fallback qualities never double-spawn!
    with _DOWNLOAD_LOCK:
        for existing in _DOWNLOAD_JOBS.values():
            if existing["status"] in ("queued", "starting", "downloading") and (
                (existing["video_id"] == vid and existing["quality"] == chosen_q)
                or existing["filename"] == filename
            ):
                return {k: v for k, v in existing.items() if not k.startswith("_")}

    job_id = uuid.uuid4().hex[:10]
    # Resumable .part path keyed by video_id + chosen_q (safe across restarts & deduplicated against concurrent writers)
    safe_vid_key = re.sub(r"[^a-zA-Z0-9_-]", "_", vid)[:32] or job_id
    part_path = os.path.join(DOWNLOADS_DIR, f".turbo_{safe_vid_key}_{chosen_q}p.mp4.part")
    worker_fn = _run_hls_turbo_download_worker if use_hls_dl else _run_turbo_download_worker

    job = {
        "job_id": job_id,
        "video_id": vid,
        "title": vinfo["title"],
        "quality": chosen_q,
        "filename": filename,
        "thumbnail": vinfo.get("thumbnail") or "",
        "duration": vinfo.get("duration") or "",
        "status": "queued",
        "downloaded_bytes": 0,
        "total_bytes": 0,
        "percent": 0.0,
        "speed_bps": 0,
        "error": "",
        "started_at": time.time(),
        "_cancel": False,
        "_worker_fn": worker_fn,
        "_worker_args": None,
    }
    job["_worker_args"] = (job, cdn_url, part_path, final_path, vinfo)

    with _DOWNLOAD_LOCK:
        _DOWNLOAD_JOBS[job_id] = job

    _pump_download_queue()
    return {k: v for k, v in job.items() if not k.startswith("_")}


def _finalize_completed_download(job, final_path, vinfo):
    total_bytes = os.path.getsize(final_path)
    with _DOWNLOAD_LOCK:
        job["status"] = "completed"
        job["percent"] = 100.0
        job["total_bytes"] = total_bytes
        job["downloaded_bytes"] = total_bytes
        job["speed_bps"] = 0

        existing_entries = load_downloads_index()
        prev_e = next((e for e in existing_entries if e.get("filename") == job["filename"]), None)
        entries = [e for e in existing_entries if e.get("filename") != job["filename"]]
        entries.insert(
            0,
            {
                "filename": job["filename"],
                "id": vinfo["id"],
                "title": vinfo["title"],
                "quality": job["quality"],
                "duration": vinfo.get("duration") or "",
                "duration_seconds": int(vinfo.get("duration_seconds") or (prev_e or {}).get("duration_seconds") or 0),
                "progress_sec": int((prev_e or {}).get("progress_sec") or 0),
                "thumbnail": vinfo.get("thumbnail") or "",
                "uploader": vinfo.get("uploader") or "",
                "uploader_path": vinfo.get("uploader_path") or "",
                "stars": vinfo.get("stars") or [],
                "tags": vinfo.get("tags") or [],
                "size_bytes": total_bytes,
                "completed_at": int(time.time()),
            },
        )
        save_downloads_index(entries)


def _run_hls_turbo_download_worker(job, master_or_media_url, part_path, final_path, vinfo):
    WORKERS = 10
    try:
        hdrs = {"Referer": "https://www.pornhub.com/"}
        mt = http_get_text(master_or_media_url, timeout=12, extra_headers=hdrs)
        child_url, ct = master_or_media_url, mt
        if "#EXTINF" not in mt:
            rel = [l.strip() for l in mt.splitlines() if l.strip() and not l.startswith("#")]
            if not rel:
                raise RuntimeError("Empty HLS playlist")
            child_url = urllib.parse.urljoin(master_or_media_url, rel[0])
            ct = http_get_text(child_url, timeout=12, extra_headers=hdrs)

        init_m = re.search(r'#EXT-X-MAP:URI="([^"]+)"', ct)
        init_url = urllib.parse.urljoin(child_url, init_m.group(1)) if init_m else None
        seg_urls = [
            urllib.parse.urljoin(child_url, ln.strip())
            for ln in ct.splitlines()
            if ln.strip() and not ln.strip().startswith("#")
        ]
        if not seg_urls:
            raise RuntimeError("No HLS media segments found")

        all_urls = ([init_url] if init_url else []) + seg_urls
        n_parts = len(all_urls)
        seg_dir = part_path + "_segs"
        os.makedirs(seg_dir, exist_ok=True)

        with _DOWNLOAD_LOCK:
            job["status"] = "downloading"

        t_start = time.time()
        done_count = [0]

        def fetch_idx(idx_url):
            idx, u = idx_url
            if job.get("_cancel"):
                return 0
            seg_file = os.path.join(seg_dir, f"{idx:06d}.seg")
            if os.path.isfile(seg_file) and os.path.getsize(seg_file) > 0:
                sz = os.path.getsize(seg_file)
            else:
                data, _ = ka_fetch_bytes(u, headers=hdrs, timeout=20, retries=3)
                if job.get("_cancel"):
                    return 0
                with open(seg_file, "wb") as sf:
                    sf.write(data)
                sz = len(data)
            with _DOWNLOAD_LOCK:
                done_count[0] += 1
                job["downloaded_bytes"] += sz
                elapsed = max(0.15, time.time() - t_start)
                job["speed_bps"] = int(job["downloaded_bytes"] / elapsed)
                job["percent"] = round(min(99.5, (done_count[0] / n_parts) * 100.0), 1)
                if done_count[0] > 0:
                    job["total_bytes"] = int(job["downloaded_bytes"] * (n_parts / done_count[0]))
            return sz

        with ThreadPoolExecutor(max_workers=WORKERS) as pool:
            futs = [pool.submit(fetch_idx, (i, u)) for i, u in enumerate(all_urls)]
            for fut in as_completed(futs):
                fut.result()
                if job.get("_cancel"):
                    break

        if job.get("_cancel"):
            with _DOWNLOAD_LOCK:
                job["status"] = "cancelled"
                job["speed_bps"] = 0
            shutil.rmtree(seg_dir, ignore_errors=True)
            return

        with open(part_path, "wb") as out_f:
            for i in range(n_parts):
                sf_path = os.path.join(seg_dir, f"{i:06d}.seg")
                with open(sf_path, "rb") as sf:
                    shutil.copyfileobj(sf, out_f)
        shutil.rmtree(seg_dir, ignore_errors=True)

        # If MPEG-TS (no EXT-X-MAP) and FFmpeg is available on Desktop, losslessly remux to MP4
        ff = _resolve_ffmpeg() if not IS_ANDROID else ""
        if not init_url and ff:
            remux_path = part_path + ".remux.mp4"
            r = subprocess.run(
                [ff, "-y", "-loglevel", "error", "-i", part_path, "-c", "copy", "-movflags", "+faststart", remux_path],
                timeout=120,
                **_quiet_subprocess_kwargs(),
            )
            if r.returncode == 0 and os.path.isfile(remux_path) and os.path.getsize(remux_path) > 0:
                os.replace(remux_path, part_path)
            elif os.path.exists(remux_path):
                os.remove(remux_path)

        os.replace(part_path, final_path)
        _finalize_completed_download(job, final_path, vinfo)

    except Exception as exc:
        with _DOWNLOAD_LOCK:
            job["status"] = "error"
            job["error"] = str(exc)
            job["speed_bps"] = 0
        record_server_error("hls_turbo_dl", exc)
    finally:
        _pump_download_queue()


def _run_turbo_download_worker(job, cdn_url, part_path, final_path, vinfo):
    # 1.4 MB chunks stay inside CDN burst window while reusing Keep-Alive TLS connections from _KA_POOL
    CHUNK_SIZE = 1_400_000
    WORKERS = 10
    meta_path = part_path + ".resume.json"

    try:
        _, pr_hdrs = ka_fetch_bytes(
            cdn_url,
            headers={
                "Referer": "https://www.pornhub.com/",
                "Range": "bytes=0-0",
                "Accept-Encoding": "identity",
            },
            timeout=14,
            retries=2,
        )
        cr = pr_hdrs.get("content-range") or ""
        m = re.search(r"/(\d+)$", cr)
        total_bytes = int(m.group(1)) if m else int(pr_hdrs.get("content-length") or 0)

        if total_bytes <= 0:
            raise RuntimeError("Could not determine video byte size from CDN")

        ranges = []
        offset = 0
        while offset < total_bytes:
            end = min(total_bytes - 1, offset + CHUNK_SIZE - 1)
            ranges.append((offset, end))
            offset = end + 1

        # Check resumable .part + .resume.json bitmap
        done_indices = set()
        if os.path.isfile(part_path) and os.path.getsize(part_path) == total_bytes and os.path.isfile(meta_path):
            try:
                with open(meta_path, "r", encoding="utf-8") as mf:
                    mdata = json.load(mf)
                if mdata.get("total_bytes") == total_bytes and mdata.get("chunk_size") == CHUNK_SIZE:
                    done_indices = {int(i) for i in (mdata.get("done") or []) if 0 <= int(i) < len(ranges)}
            except Exception:
                done_indices = set()

        if not done_indices:
            with open(part_path, "wb") as fp:
                fp.truncate(total_bytes)

        already_bytes = sum((ranges[i][1] - ranges[i][0] + 1) for i in done_indices)
        with _DOWNLOAD_LOCK:
            job["total_bytes"] = total_bytes
            job["downloaded_bytes"] = already_bytes
            job["percent"] = round(min(99.9, (already_bytes / total_bytes) * 100.0), 1)
            job["status"] = "downloading"

        file_lock = threading.Lock()
        t_start = time.time()
        session_dl_bytes = [0]

        def _persist_resume_bitmap():
            try:
                tmp_m = meta_path + ".tmp"
                with open(tmp_m, "w", encoding="utf-8") as mf:
                    json.dump(
                        {"total_bytes": total_bytes, "chunk_size": CHUNK_SIZE, "done": sorted(done_indices)},
                        mf,
                    )
                os.replace(tmp_m, meta_path)
            except Exception:
                pass

        def download_range(idx_and_range):
            c_idx, (start_b, end_b) = idx_and_range
            if job.get("_cancel"):
                return 0
            data, _ = ka_fetch_bytes(
                cdn_url,
                headers={
                    "Referer": "https://www.pornhub.com/",
                    "Range": f"bytes={start_b}-{end_b}",
                    "Accept-Encoding": "identity",
                },
                timeout=20,
                retries=3,
            )
            if job.get("_cancel"):
                return 0
            with file_lock:
                with open(part_path, "r+b") as out_f:
                    out_f.seek(start_b)
                    out_f.write(data)
                done_indices.add(c_idx)
                if len(done_indices) % 6 == 0:
                    _persist_resume_bitmap()
            with _DOWNLOAD_LOCK:
                session_dl_bytes[0] += len(data)
                job["downloaded_bytes"] += len(data)
                elapsed = max(0.15, time.time() - t_start)
                job["speed_bps"] = int(session_dl_bytes[0] / elapsed)
                job["percent"] = round(
                    min(99.9, (job["downloaded_bytes"] / total_bytes) * 100.0), 1
                )
            return len(data)

        pending_work = [(i, r) for i, r in enumerate(ranges) if i not in done_indices]
        if pending_work:
            with ThreadPoolExecutor(max_workers=WORKERS) as pool:
                futs = [pool.submit(download_range, item) for item in pending_work]
                for fut in as_completed(futs):
                    fut.result()
                    if job.get("_cancel"):
                        break

        if job.get("_cancel"):
            with _DOWNLOAD_LOCK:
                job["status"] = "cancelled"
                job["speed_bps"] = 0
            for p in (part_path, meta_path):
                try:
                    if os.path.exists(p):
                        os.remove(p)
                except OSError:
                    pass
            return

        os.replace(part_path, final_path)
        if os.path.exists(meta_path):
            try:
                os.remove(meta_path)
            except OSError:
                pass
        _finalize_completed_download(job, final_path, vinfo)

    except Exception as exc:
        # Keep .part + .resume.json intact on network errors so user can retry & resume seamlessly!
        with _DOWNLOAD_LOCK:
            job["status"] = "error"
            job["error"] = f"{exc} (Click Turbo DL again to resume)"
            job["speed_bps"] = 0
        record_server_error("mp4_turbo_dl", exc)
    finally:
        _pump_download_queue()


def cancel_turbo_download(job_id):
    with _DOWNLOAD_LOCK:
        job = _DOWNLOAD_JOBS.get(job_id)
        if not job:
            return {"ok": False, "error": "Job not found"}
        was_queued = job.get("status") == "queued"
        job["_cancel"] = True
        if job["status"] not in ("completed", "error"):
            job["status"] = "cancelled"
    if was_queued:
        _pump_download_queue()
    return {"ok": True}


def delete_downloaded_file(filename):
    safe = os.path.basename(filename or "")
    if not safe or not safe.lower().endswith(".mp4"):
        raise ValueError("Invalid filename")
    fpath = os.path.join(DOWNLOADS_DIR, safe)
    with _DOWNLOAD_LOCK:
        if os.path.isfile(fpath):
            os.remove(fpath)
        th_file = os.path.join(_thumbs_dir(), _thumb_filename_for_video(safe))
        if os.path.isfile(th_file):
            try:
                os.remove(th_file)
            except OSError:
                pass
        entries = [e for e in load_downloads_index() if e.get("filename") != safe]
        save_downloads_index(entries)
        # Also remove completed job entries for this file
        to_pop = [
            jid
            for jid, j in _DOWNLOAD_JOBS.items()
            if j.get("filename") == safe and j.get("status") in ("completed", "cancelled", "error")
        ]
        for jid in to_pop:
            _DOWNLOAD_JOBS.pop(jid, None)
    return {"ok": True}


# ============================================================================
# MANUAL DOWNLOADS MANAGEMENT (MDM / LIBRARY MANAGER) & "I FUCKED UP" REPAIR
# ============================================================================
_VIEWKEY_URL_RE = re.compile(r"(?:viewkey=|/embed/)([a-zA-Z0-9_-]{8,24})", re.I)
_VIEWKEY_FILENAME_RE = re.compile(r"(?<![a-zA-Z0-9])(ph[0-9a-f]{11,16})(?![a-zA-Z0-9])", re.I)
_RES_TAG_RE = re.compile(r"(?<![0-9])(2160|1440|1080|720|480|360|240)[pP](?![a-zA-Z0-9])")


def _extract_viewkey_any(val):
    raw = str(val or "").strip()
    if not raw or raw.lower().startswith("local-"):
        return ""
    m = _VIEWKEY_URL_RE.search(raw)
    if m:
        return m.group(1)
    if re.fullmatch(r"ph[0-9a-f]{10,18}", raw, re.I) or re.fullmatch(r"[0-9]{6,16}", raw):
        return raw
    if re.fullmatch(r"[a-zA-Z0-9]{10,22}", raw) and " " not in raw:
        return raw
    return ""


def _fmt_duration_sec(sec):
    if not sec or sec <= 0:
        return ""
    total = int(round(float(sec)))
    s = total % 60
    m = (total // 60) % 60
    h = total // 3600
    return f"{h}:{m:02d}:{s:02d}" if h > 0 else f"{m}:{s:02d}"


def _parse_duration_str_to_sec(dur_str):
    parts = [p.strip() for p in str(dur_str or "").strip().split(":") if p.strip().isdigit()]
    if len(parts) == 2:
        return int(parts[0]) * 60 + int(parts[1])
    if len(parts) == 3:
        return int(parts[0]) * 3600 + int(parts[1]) * 60 + int(parts[2])
    return 0


def _dims_to_quality(width, height, filename_hint=""):
    w, h = int(width or 0), int(height or 0)
    short = min(w, h) if (w > 0 and h > 0) else max(w, h)
    if short >= 1900:
        return 2160
    if short >= 1260:
        return 1440
    if short >= 940:
        return 1080
    if short >= 620:
        return 720
    if short >= 410:
        return 480
    if short >= 310:
        return 360
    if short > 0:
        return 240
    m = _RES_TAG_RE.search(filename_hint or "")
    if m:
        return int(m.group(1))
    if re.search(r"\b4k\b", filename_hint or "", re.I):
        return 2160
    return 0


def _clean_title_from_filename(fname):
    stem = os.path.splitext(os.path.basename(fname or ""))[0]
    # Remove embedded viewkeys, resolution tags like (1080p) / [720p] / _1080p, and common codec junk
    s = re.sub(r"[\(\[\{]\s*(?:2160|1440|1080|720|480|360|240)[pP]?\s*[\)\]\}]", " ", stem)
    s = re.sub(r"(?:^|[\s._-])(?:2160|1440|1080|720|480|360|240)[pP](?=$|[\s._-])", " ", s)
    s = re.sub(r"(?:^|[\s._-])ph[0-9a-f]{11,16}(?=$|[\s._-])", " ", s, flags=re.I)
    s = re.sub(r"(?:^|[\s._-])(?:x264|x265|h264|hevc|aac|mp4|webrip|web-dl)(?=$|[\s._-])", " ", s, flags=re.I)
    if "_" in s and s.count(" ") <= s.count("_"):
        s = s.replace("_", " ")
    if "." in s and " " not in s:
        s = s.replace(".", " ")
    s = re.sub(r"\s+", " ", s).strip(" -_.")
    return s or stem or "Untitled Video"


def _looks_like_raw_filename_title(title, filename):
    t = str(title or "").strip()
    if not t:
        return True
    stem = os.path.splitext(os.path.basename(filename or ""))[0]
    if t == filename or t.lower().endswith((".mp4", ".mkv", ".webm", ".mov")):
        return True
    if "_" in t and " " not in t:
        return True
    if _VIEWKEY_FILENAME_RE.fullmatch(t):
        return True
    if t == stem and ("_" in stem or _RES_TAG_RE.search(stem) or _VIEWKEY_FILENAME_RE.search(stem)):
        return True
    return False


def _probe_mp4_atoms(fpath):
    """Zero-dependency pure-Python ISO BMFF (.mp4/.mov/.m4v) binary header parser for duration & dimensions."""
    dur_sec = 0.0
    max_w, max_h = 0, 0

    def walk_boxes(buf, offset, end):
        nonlocal dur_sec, max_w, max_h
        pos = offset
        while pos + 8 <= end:
            sz, btype = struct.unpack(">I4s", buf[pos:pos + 8])
            hdr = 8
            if sz == 1:
                if pos + 16 > end:
                    break
                sz = struct.unpack(">Q", buf[pos + 8:pos + 16])[0]
                hdr = 16
            elif sz == 0:
                sz = end - pos
            if sz < hdr or pos + sz > end:
                break
            body_start = pos + hdr
            body_end = pos + sz

            if btype in (b"moov", b"trak", b"mdia"):
                walk_boxes(buf, body_start, body_end)
            elif btype in (b"mvhd", b"mdhd") and body_end - body_start >= 20:
                ver = buf[body_start]
                if ver == 0 and body_end - body_start >= 20:
                    ts, dur = struct.unpack(">II", buf[body_start + 12:body_start + 20])
                    if ts > 0 and dur > 0 and dur != 0xFFFFFFFF:
                        d = dur / float(ts)
                        if btype == b"mvhd" or dur_sec <= 0:
                            dur_sec = max(dur_sec, d)
                elif ver == 1 and body_end - body_start >= 32:
                    ts, dur = struct.unpack(">IQ", buf[body_start + 20:body_start + 32])
                    if ts > 0 and dur > 0 and dur != 0xFFFFFFFFFFFFFFFF:
                        d = dur / float(ts)
                        if btype == b"mvhd" or dur_sec <= 0:
                            dur_sec = max(dur_sec, d)
            elif btype == b"tkhd" and body_end - body_start >= 84:
                ver = buf[body_start]
                w_off = 88 if ver == 1 else 76
                if body_end - body_start >= w_off + 8:
                    w_fp, h_fp = struct.unpack(">II", buf[body_start + w_off:body_start + w_off + 8])
                    w = int(round(w_fp / 65536.0))
                    h = int(round(h_fp / 65536.0))
                    if w > 0 and h > 0 and (w * h) > (max_w * max_h):
                        max_w, max_h = w, h

            pos += sz

    try:
        file_size = os.path.getsize(fpath)
        with open(fpath, "rb") as f:
            fpos = 0
            while fpos + 8 <= file_size:
                f.seek(fpos)
                hdr_bytes = f.read(16)
                if len(hdr_bytes) < 8:
                    break
                sz, btype = struct.unpack(">I4s", hdr_bytes[:8])
                hdr_len = 8
                if sz == 1:
                    if len(hdr_bytes) < 16:
                        break
                    sz = struct.unpack(">Q", hdr_bytes[8:16])[0]
                    hdr_len = 16
                elif sz == 0:
                    sz = file_size - fpos
                if sz < hdr_len:
                    break
                if btype == b"moov":
                    payload_len = min(sz - hdr_len, 16 * 1024 * 1024)
                    f.seek(fpos + hdr_len)
                    moov_buf = f.read(payload_len)
                    walk_boxes(moov_buf, 0, len(moov_buf))
                    break
                fpos += sz
    except Exception:
        pass

    return {"duration_seconds": round(dur_sec, 2), "width": max_w, "height": max_h}


def _probe_video_file(fpath):
    """Probe duration, dimensions, quality tier, file size, cleaned title, and any embedded PH viewkey."""
    if not fpath or not os.path.isfile(fpath):
        raise FileNotFoundError("Selected video file was not found on disk")

    fname = os.path.basename(fpath)
    size_bytes = os.path.getsize(fpath)
    dur_sec = 0.0
    width, height = 0, 0

    ff = _resolve_ffmpeg() if not IS_ANDROID else ""
    if ff:
        try:
            proc = subprocess.run(
                [ff, "-hide_banner", "-i", fpath],
                timeout=8,
                **_quiet_subprocess_kwargs(),
            )
            info_txt = (proc.stderr or b"").decode("utf-8", "ignore")
            dm = re.search(r"Duration:\s*(\d+):(\d+):(\d+(?:\.\d+)?)", info_txt)
            if dm:
                dur_sec = int(dm.group(1)) * 3600 + int(dm.group(2)) * 60 + float(dm.group(3))
            for vm in re.finditer(r"Stream\s+#\d+:\d+[^\n]*Video:([^\n]+)", info_txt):
                vline = vm.group(1)
                rm = re.search(r"(?<![0-9x])(\d{2,5})x(\d{2,5})(?![0-9x])", vline)
                if rm:
                    width, height = int(rm.group(1)), int(rm.group(2))
                    break
        except Exception:
            pass

    if dur_sec <= 0 or width <= 0 or height <= 0:
        atom = _probe_mp4_atoms(fpath)
        if dur_sec <= 0 and atom["duration_seconds"] > 0:
            dur_sec = atom["duration_seconds"]
        if (width <= 0 or height <= 0) and atom["width"] > 0:
            width, height = atom["width"], atom["height"]

    quality = _dims_to_quality(width, height, filename_hint=fname)
    vk_m = _VIEWKEY_FILENAME_RE.search(fname)
    guessed_vk = vk_m.group(1) if vk_m else ""

    return {
        "filename": fname,
        "size_bytes": size_bytes,
        "duration_seconds": round(dur_sec, 1),
        "duration": _fmt_duration_sec(dur_sec),
        "width": width,
        "height": height,
        "quality": quality,
        "suggested_title": _clean_title_from_filename(fname),
        "guessed_viewkey": guessed_vk,
    }


def _extract_local_video_thumb(fpath, video_filename, duration_sec=0.0):
    """Extract a 480px JPEG thumbnail frame from a local video via FFmpeg and return its /api/local_thumb URL."""
    ff = _resolve_ffmpeg() if not IS_ANDROID else ""
    if not ff or not os.path.isfile(fpath):
        return ""

    th_name = _thumb_filename_for_video(video_filename)
    out_jpg = os.path.join(_thumbs_dir(), th_name)
    seek_candidates = []
    if duration_sec and duration_sec > 3.0:
        seek_candidates.append(round(min(max(2.0, duration_sec * 0.18), 45.0), 2))
    seek_candidates.append(0.5)
    seek_candidates.append(0.0)

    for sk in seek_candidates:
        try:
            cmd = [ff, "-y", "-loglevel", "error"]
            if sk > 0:
                cmd += ["-ss", str(sk)]
            cmd += ["-i", fpath, "-frames:v", "1", "-vf", "scale=480:-2", "-q:v", "4", out_jpg]
            r = subprocess.run(cmd, timeout=12, **_quiet_subprocess_kwargs())
            if r.returncode == 0 and os.path.isfile(out_jpg) and os.path.getsize(out_jpg) > 200:
                ver = int(os.path.getmtime(out_jpg))
                return f"/api/local_thumb?file={urllib.parse.quote(th_name, safe='')}&v={ver}"
        except Exception:
            continue
    return ""


def _cleanup_old_staging_files(force_all=False):
    removed = 0
    try:
        st_dir = _staging_dir()
        now = time.time()
        for fn in os.listdir(st_dir):
            fp = os.path.join(st_dir, fn)
            if os.path.isfile(fp) and (force_all or now - os.path.getmtime(fp) > 7200):
                try:
                    os.remove(fp)
                    removed += 1
                except OSError:
                    pass
    except Exception:
        pass
    return {"ok": True, "removed": removed}


def pick_local_folder_dialog():
    """Open native Desktop OS folder picker for MDM Batch Folder Import."""
    if IS_ANDROID:
        return {"ok": False, "error": "Folder batch scan is a Desktop feature"}
    chosen = ""
    env = os.environ.copy()
    env["PYTHONIOENCODING"] = "utf-8"

    if os.name == "nt":
        py_win_dir = r"""
import sys
chosen = ""
try:
    import tkinter as tk
    from tkinter import filedialog
    r = tk.Tk()
    r.withdraw()
    try:
        r.attributes("-topmost", True)
    except Exception:
        pass
    r.update()
    chosen = filedialog.askdirectory(
        parent=r,
        title="Select Video Folder to Scan for PH-Explorer Offline Library",
        mustexist=True,
    ) or ""
    r.destroy()
except Exception:
    pass
sys.stdout.write(chosen)
sys.stdout.flush()
"""
        pyw = os.path.join(os.path.dirname(sys.executable), "pythonw.exe")
        py_bin = pyw if os.path.isfile(pyw) else sys.executable
        proc = subprocess.run(
            [py_bin, "-c", py_win_dir],
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            env=env,
            timeout=300,
        )
        chosen = (proc.stdout or b"").decode("utf-8", "ignore").strip()
    elif sys.platform == "darwin":
        proc = subprocess.run(
            ["osascript", "-e", 'POSIX path of (choose folder with prompt "Select Video Folder")'],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=300,
        )
        chosen = (proc.stdout or b"").decode("utf-8", "ignore").strip()
    else:
        py_tk = (
            "import sys, tkinter as tk; from tkinter import filedialog; "
            "r = tk.Tk(); r.withdraw(); r.attributes('-topmost', True); r.update(); "
            "p = filedialog.askdirectory(parent=r, title='Select Video Folder', mustexist=True); "
            "r.destroy(); sys.stdout.write(p or '')"
        )
        proc = subprocess.run(
            [sys.executable, "-c", py_tk],
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            env=env,
            timeout=300,
        )
        chosen = (proc.stdout or b"").decode("utf-8", "ignore").strip()

    if not chosen:
        return {"ok": True, "cancelled": True, "folder": "", "items": []}
    return scan_local_video_folder(chosen)


def scan_local_video_folder(folder_path):
    abs_dir = os.path.abspath(str(folder_path or "").strip().strip('"'))
    if not abs_dir or not os.path.isdir(abs_dir):
        raise FileNotFoundError("Folder not found on disk")
    video_exts = (".mp4", ".mkv", ".webm", ".mov", ".m4v", ".ts")
    items = []
    abs_dl = os.path.normcase(os.path.abspath(DOWNLOADS_DIR))
    existing_fnames = {
        str(e.get("filename") or "").lower() for e in load_downloads_index() if e.get("filename")
    }
    for fn in sorted(os.listdir(abs_dir)):
        if not fn.lower().endswith(video_exts):
            continue
        fp = os.path.join(abs_dir, fn)
        if not os.path.isfile(fp):
            continue
        in_dl = os.path.normcase(abs_dir) == abs_dl
        if in_dl and fn.lower() in existing_fnames:
            continue
        try:
            pr = _probe_video_file(fp)
            items.append({
                "path": fp,
                "filename": fn,
                "suggested_title": pr.get("suggested_title") or _clean_title_from_filename(fn),
                "size_bytes": pr.get("size_bytes") or os.path.getsize(fp),
                "duration": pr.get("duration") or "",
                "quality": pr.get("quality") or 0,
                "guessed_viewkey": pr.get("guessed_viewkey") or "",
                "already_in_downloads": in_dl,
            })
        except Exception:
            continue
        if len(items) >= 200:
            break
    return {
        "ok": True,
        "cancelled": False,
        "folder": abs_dir,
        "count": len(items),
        "items": items,
    }


def batch_import_folder_videos(payload):
    paths = payload.get("paths") or []
    if not isinstance(paths, list) or not paths:
        raise ValueError("Select at least one video file to import")
    transfer_mode = "move" if str(payload.get("transfer_mode") or "copy").lower() == "move" else "copy"
    gen_thumbs = bool(payload.get("generate_local_thumb", True))
    fetch_ph = bool(payload.get("auto_fetch_ph", True))

    imported = 0
    errors = []
    for raw_p in paths[:200]:
        fp = str(raw_p or "").strip()
        if not fp or not os.path.isfile(fp):
            continue
        try:
            fn = os.path.basename(fp)
            pr = _probe_video_file(fp)
            vk = pr.get("guessed_viewkey") or ""
            meta = {
                "id": vk,
                "ph_url": f"https://www.pornhub.com/view_video.php?viewkey={vk}" if vk else "",
                "title": pr.get("suggested_title") or _clean_title_from_filename(fn),
                "quality": pr.get("quality") or 0,
                "duration": pr.get("duration") or "",
                "uploader": "Offline Library",
                "uploader_path": "",
                "stars": [],
                "tags": [],
                "thumbnail": "",
            }
            if vk and fetch_ph:
                try:
                    w = get_video_watch_details(vk)
                    v = w.get("video") or {}
                    if v.get("title"):
                        meta["title"] = v["title"]
                    if v.get("poster") or v.get("thumbnail"):
                        meta["thumbnail"] = v.get("poster") or v.get("thumbnail")
                    if v.get("uploader"):
                        meta["uploader"] = v["uploader"]
                        meta["uploader_path"] = v.get("uploader_path") or ""
                    if v.get("stars"):
                        meta["stars"] = v["stars"]
                    meta["tags"] = list(dict.fromkeys((v.get("categories") or []) + (v.get("tags") or [])))
                except Exception:
                    pass
            import_or_update_library_video({
                "source_path": fp,
                "transfer_mode": transfer_mode,
                "generate_local_thumb": gen_thumbs,
                "metadata": meta,
            })
            imported += 1
        except Exception as exc:
            errors.append(f"{os.path.basename(fp)}: {exc}")

    return {"ok": True, "imported": imported, "errors": errors[:10]}


def pick_local_video_dialog():
    """Open native Desktop OS file picker and return the selected path + auto-probed technical metadata."""
    if IS_ANDROID:
        return {"ok": False, "use_upload": True, "error": "Native desktop file dialog not used on Android"}

    chosen = ""
    env = os.environ.copy()
    env["PYTHONIOENCODING"] = "utf-8"

    if os.name == "nt":
        py_win_picker = r"""
import sys
chosen = ""
try:
    import tkinter as tk
    from tkinter import filedialog
    r = tk.Tk()
    r.withdraw()
    try:
        r.attributes("-topmost", True)
    except Exception:
        pass
    r.update()
    chosen = filedialog.askopenfilename(
        parent=r,
        title="Select Local Video for PH-Explorer Offline Library",
        filetypes=[
            ("Video Files", "*.mp4 *.mkv *.webm *.mov *.m4v *.ts"),
            ("All Files", "*.*"),
        ],
    ) or ""
    r.destroy()
except Exception:
    import ctypes
    from ctypes import wintypes
    class OPENFILENAMEW(ctypes.Structure):
        _fields_ = [
            ("lStructSize", wintypes.DWORD),
            ("hwndOwner", wintypes.HWND),
            ("hInstance", wintypes.HINSTANCE),
            ("lpstrFilter", wintypes.LPCWSTR),
            ("lpstrCustomFilter", wintypes.LPWSTR),
            ("nMaxCustFilter", wintypes.DWORD),
            ("nFilterIndex", wintypes.DWORD),
            ("lpstrFile", wintypes.LPWSTR),
            ("nMaxFile", wintypes.DWORD),
            ("lpstrFileTitle", wintypes.LPWSTR),
            ("nMaxFileTitle", wintypes.DWORD),
            ("lpstrInitialDir", wintypes.LPCWSTR),
            ("lpstrTitle", wintypes.LPCWSTR),
            ("Flags", wintypes.DWORD),
            ("nFileOffset", wintypes.WORD),
            ("nFileExtension", wintypes.WORD),
            ("lpstrDefExt", wintypes.LPCWSTR),
            ("lCustData", wintypes.LPARAM),
            ("lpfnHook", ctypes.c_void_p),
            ("lpTemplateName", wintypes.LPCWSTR),
            ("pvReserved", ctypes.c_void_p),
            ("dwReserved", wintypes.DWORD),
            ("FlagsEx", wintypes.DWORD),
        ]
    buf = ctypes.create_unicode_buffer(4096)
    ofn = OPENFILENAMEW()
    ofn.lStructSize = ctypes.sizeof(OPENFILENAMEW)
    ofn.hwndOwner = ctypes.windll.user32.GetForegroundWindow()
    ofn.lpstrFilter = "Video Files (*.mp4;*.mkv;*.webm;*.mov;*.m4v;*.ts)\0*.mp4;*.mkv;*.webm;*.mov;*.m4v;*.ts\0All Files (*.*)\0*.*\0\0"
    ofn.lpstrFile = ctypes.cast(buf, wintypes.LPWSTR)
    ofn.nMaxFile = 4096
    ofn.lpstrTitle = "Select Local Video for PH-Explorer Offline Library"
    ofn.Flags = 0x00080000 | 0x00001000 | 0x00000800 | 0x00000008
    if ctypes.windll.comdlg32.GetOpenFileNameW(ctypes.byref(ofn)):
        chosen = buf.value
sys.stdout.write(chosen)
sys.stdout.flush()
"""
        pyw = os.path.join(os.path.dirname(sys.executable), "pythonw.exe")
        py_bin = pyw if os.path.isfile(pyw) else sys.executable
        proc = subprocess.run(
            [py_bin, "-c", py_win_picker],
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            env=env,
            timeout=300,
        )
        if proc.returncode != 0:
            err_txt = (proc.stderr or b"").decode("utf-8", "ignore").strip()
            return {"ok": False, "use_upload": True, "error": err_txt or "Native file dialog unavailable"}
        chosen = (proc.stdout or b"").decode("utf-8", "ignore").strip()
    elif sys.platform == "darwin":
        proc = subprocess.run(
            ["osascript", "-e", 'POSIX path of (choose file with prompt "Select Local Video")'],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=300,
        )
        chosen = (proc.stdout or b"").decode("utf-8", "ignore").strip()
    else:
        py_tk = (
            "import sys, tkinter as tk; from tkinter import filedialog; "
            "r = tk.Tk(); r.withdraw(); r.attributes('-topmost', True); r.update(); "
            "p = filedialog.askopenfilename(parent=r, title='Select Local Video', "
            "filetypes=[('Video Files', '*.mp4 *.mkv *.webm *.mov *.m4v *.ts'), ('All Files', '*.*')]); "
            "r.destroy(); sys.stdout.write(p or '')"
        )
        proc = subprocess.run(
            [sys.executable, "-c", py_tk],
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            env=env,
            timeout=300,
        )
        if proc.returncode != 0:
            return {"ok": False, "use_upload": True, "error": "Native file dialog unavailable"}
        chosen = (proc.stdout or b"").decode("utf-8", "ignore").strip()

    if not chosen:
        return {"ok": True, "cancelled": True}

    abs_chosen = os.path.abspath(chosen)
    if not os.path.isfile(abs_chosen):
        raise FileNotFoundError("Selected file could not be accessed")

    probe = _probe_video_file(abs_chosen)
    in_downloads = (
        os.path.normcase(os.path.abspath(os.path.dirname(abs_chosen)))
        == os.path.normcase(os.path.abspath(DOWNLOADS_DIR))
    )
    return {
        "ok": True,
        "cancelled": False,
        "path": abs_chosen,
        "already_in_downloads": in_downloads,
        "probe": probe,
    }


def _unique_dest_mp4_name(desired_title, quality):
    safe_base = re.sub(r'[<>:"/\\|?*\x00-\x1f]', "_", str(desired_title or "").strip()).strip(" .")[:85] or "Local_Video"
    # Avoid doubling (1080p) if title already ends with it
    suffix = f" ({int(quality)}p)" if quality and not re.search(rf"\({int(quality)}p\)\s*$", safe_base, re.I) else ""
    candidate = f"{safe_base}{suffix}.mp4"
    if not os.path.exists(os.path.join(DOWNLOADS_DIR, candidate)):
        return candidate
    idx = 2
    while True:
        cand = f"{safe_base}{suffix} ({idx}).mp4"
        if not os.path.exists(os.path.join(DOWNLOADS_DIR, cand)):
            return cand
        idx += 1


def _normalize_string_list(val):
    if isinstance(val, list):
        raw_items = [str(x).strip() for x in val]
    else:
        raw_items = [x.strip() for x in str(val or "").split(",")]
    out = []
    seen = set()
    for item in raw_items:
        if item and item.lower() not in seen:
            seen.add(item.lower())
            out.append(item)
    return out


def import_or_update_library_video(payload):
    """Import an external local video (Copy or Cut/Move) or update metadata on an existing Offline Library video."""
    ensure_downloads_dir()
    _cleanup_old_staging_files()

    existing_fname = os.path.basename(str(payload.get("existing_filename") or "").strip())
    source_path = str(payload.get("source_path") or "").strip()
    transfer_mode = str(payload.get("transfer_mode") or "copy").strip().lower()
    if transfer_mode not in ("copy", "move"):
        transfer_mode = "copy"
    gen_local_thumb = bool(payload.get("generate_local_thumb", False))
    meta_in = payload.get("metadata") or {}

    if existing_fname:
        dest_fname = existing_fname
        dest_path = os.path.join(DOWNLOADS_DIR, dest_fname)
        if not os.path.isfile(dest_path):
            raise FileNotFoundError(f"Offline video '{existing_fname}' not found in Downloads")
    else:
        if not source_path or not os.path.isfile(source_path):
            raise FileNotFoundError("Please select a valid local video file first")

        abs_src = os.path.abspath(source_path)
        abs_dl_dir = os.path.abspath(DOWNLOADS_DIR)
        abs_stage_dir = os.path.abspath(_staging_dir())
        src_parent = os.path.abspath(os.path.dirname(abs_src))

        is_staged = os.path.normcase(src_parent) == os.path.normcase(abs_stage_dir)
        already_in_dl = (
            os.path.normcase(src_parent) == os.path.normcase(abs_dl_dir)
            and abs_src.lower().endswith(".mp4")
        )

        raw_q = int(meta_in.get("quality") or 0)
        desired_title = str(meta_in.get("title") or "").strip() or _clean_title_from_filename(os.path.basename(abs_src))

        if already_in_dl:
            dest_fname = os.path.basename(abs_src)
            dest_path = abs_src
        else:
            dest_fname = _unique_dest_mp4_name(desired_title, raw_q)
            dest_path = os.path.join(DOWNLOADS_DIR, dest_fname)
            src_ext = os.path.splitext(abs_src)[1].lower()
            ff = _resolve_ffmpeg() if not IS_ANDROID else ""

            if src_ext != ".mp4" and ff:
                tmp_remux = dest_path + ".import.mp4"
                r = subprocess.run(
                    [ff, "-y", "-loglevel", "error", "-i", abs_src, "-c", "copy", "-movflags", "+faststart", tmp_remux],
                    timeout=300,
                    **_quiet_subprocess_kwargs(),
                )
                if r.returncode != 0 or not os.path.isfile(tmp_remux) or os.path.getsize(tmp_remux) == 0:
                    # Fallback re-encode if container codecs couldn't stream-copy into MP4
                    r2 = subprocess.run(
                        [
                            ff, "-y", "-loglevel", "error", "-i", abs_src,
                            "-c:v", "libx264", "-preset", "veryfast", "-crf", "21",
                            "-c:a", "aac", "-movflags", "+faststart", tmp_remux,
                        ],
                        timeout=900,
                        **_quiet_subprocess_kwargs(),
                    )
                    if r2.returncode != 0 or not os.path.isfile(tmp_remux) or os.path.getsize(tmp_remux) == 0:
                        if os.path.exists(tmp_remux):
                            os.remove(tmp_remux)
                        raise RuntimeError("Could not convert non-MP4 video into MP4 container")
                os.replace(tmp_remux, dest_path)
                if transfer_mode == "move" or is_staged:
                    try:
                        os.remove(abs_src)
                    except OSError:
                        pass
            else:
                if transfer_mode == "move" or is_staged:
                    shutil.move(abs_src, dest_path)
                else:
                    shutil.copy2(abs_src, dest_path)

    probe = _probe_video_file(dest_path)
    ph_id = _extract_viewkey_any(meta_in.get("ph_url") or meta_in.get("id") or "")
    final_id = ph_id or (str(meta_in.get("id") or "").strip() if str(meta_in.get("id") or "").startswith("local-") else f"local-{dest_fname}")

    title_val = str(meta_in.get("title") or "").strip()
    if not title_val:
        title_val = os.path.splitext(dest_fname)[0]

    try:
        quality_val = int(meta_in.get("quality") or 0)
    except (ValueError, TypeError):
        quality_val = 0
    if quality_val <= 0:
        quality_val = probe["quality"]

    dur_val = str(meta_in.get("duration") or "").strip() or probe["duration"]
    thumb_val = str(meta_in.get("thumbnail") or "").strip()
    if not thumb_val and gen_local_thumb:
        thumb_val = _extract_local_video_thumb(dest_path, dest_fname, probe["duration_seconds"])

    uploader_val = str(meta_in.get("uploader") or "").strip() or "Offline Library"
    uploader_path_val = str(meta_in.get("uploader_path") or "").strip()
    stars_val = _normalize_string_list(meta_in.get("stars"))
    tags_val = _normalize_string_list(meta_in.get("tags"))
    size_bytes = os.path.getsize(dest_path)

    with _DOWNLOAD_LOCK:
        existing_entries = load_downloads_index()
        prev_entry = next((e for e in existing_entries if e.get("filename") == dest_fname), None)
        completed_ts = int((prev_entry or {}).get("completed_at") or time.time())
        record = {
            "filename": dest_fname,
            "id": final_id,
            "title": title_val,
            "quality": quality_val,
            "duration": dur_val,
            "thumbnail": thumb_val,
            "uploader": uploader_val,
            "uploader_path": uploader_path_val,
            "stars": stars_val,
            "tags": tags_val,
            "size_bytes": size_bytes,
            "completed_at": completed_ts,
        }
        updated_entries = [e for e in existing_entries if e.get("filename") != dest_fname]
        updated_entries.insert(0, record)
        save_downloads_index(updated_entries)

    return {
        "ok": True,
        "item": {
            **record,
            "has_index_meta": True,
            "local_stream_url": f"/api/local_video?file={urllib.parse.quote(dest_fname, safe='')}",
        },
    }


def _norm_match_key(text):
    return re.sub(r"[^a-z0-9]+", "", str(text or "").lower())


def _match_entries_to_disk_files(entries, disk_mp4s):
    """Smartly match index entries (even with slightly edited filenames) to actual .mp4 files on disk."""
    matched = {}
    remaining_files = set(disk_mp4s)
    lower_map = {fn.lower(): fn for fn in disk_mp4s}

    unmatched_entries = []
    # Pass 1: exact or case-insensitive filename match
    for ent in entries:
        fn = str(ent.get("filename") or "").strip()
        base = os.path.basename(fn) if fn else ""
        target = base if base in remaining_files else lower_map.get(base.lower(), "")
        if target and target in remaining_files:
            matched[target] = dict(ent, filename=target)
            remaining_files.remove(target)
        else:
            unmatched_entries.append(ent)

    # Pass 2: match orphaned entries by Pornhub viewkey or normalized title stem
    if unmatched_entries and remaining_files:
        norm_disk = {fn: _norm_match_key(_clean_title_from_filename(fn)) for fn in remaining_files}
        for ent in list(unmatched_entries):
            vk = _extract_viewkey_any(ent.get("id") or "")
            ent_title_norm = _norm_match_key(ent.get("title") or _clean_title_from_filename(ent.get("filename") or ""))
            hit = ""
            if vk:
                for fn in remaining_files:
                    if vk.lower() in fn.lower():
                        hit = fn
                        break
            if not hit and len(ent_title_norm) >= 5:
                for fn in remaining_files:
                    dn = norm_disk.get(fn, "")
                    if dn and (dn == ent_title_norm or (len(dn) >= 8 and (dn in ent_title_norm or ent_title_norm in dn))):
                        hit = fn
                        break
            if hit:
                matched[hit] = dict(ent, filename=hit)
                remaining_files.remove(hit)
                unmatched_entries.remove(ent)

    return matched, unmatched_entries


def _is_thumb_broken_or_empty(thumb_str):
    t = str(thumb_str or "").strip()
    if not t:
        return True
    if t.startswith("/api/local_thumb"):
        qs = urllib.parse.parse_qs(urllib.parse.urlsplit(t).query)
        fn = os.path.basename((qs.get("file") or [""])[0])
        if not fn or not os.path.isfile(os.path.join(_thumbs_dir(), fn)):
            return True
    return False


def diagnose_offline_library():
    """Non-destructive health check for 'I Fucked Up' Repair Mode."""
    ensure_downloads_dir()
    with _DOWNLOAD_LOCK:
        idx_info = inspect_downloads_index_raw()
        disk_mp4s = sorted(
            fn
            for fn in os.listdir(DOWNLOADS_DIR)
            if fn.lower().endswith(".mp4") and os.path.isfile(os.path.join(DOWNLOADS_DIR, fn))
        )
        active_entries = idx_info["entries"] if idx_info["valid"] else idx_info["salvaged"]
        matched_map, orphaned = _match_entries_to_disk_files(active_entries, disk_mp4s)

        missing_thumbs = 0
        raw_titles = 0
        missing_tech = 0
        rehydratable_ph = 0

        for fn in disk_mp4s:
            meta = matched_map.get(fn) or {}
            thumb_bad = _is_thumb_broken_or_empty(meta.get("thumbnail"))
            title_raw = _looks_like_raw_filename_title(meta.get("title"), fn)
            no_tech = not meta.get("duration") or not meta.get("quality")
            vk = _extract_viewkey_any(meta.get("id") or "") or (
                _VIEWKEY_FILENAME_RE.search(fn).group(1) if _VIEWKEY_FILENAME_RE.search(fn) else ""
            )

            if thumb_bad:
                missing_thumbs += 1
            if title_raw:
                raw_titles += 1
            if no_tech:
                missing_tech += 1
            if vk and (thumb_bad or title_raw or not meta.get("stars") or not meta.get("tags")):
                rehydratable_ph += 1

        unindexed_count = sum(1 for fn in disk_mp4s if fn not in matched_map)
        needs_attention = (
            (not idx_info["valid"] and idx_info["exists"])
            or missing_thumbs > 0
            or raw_titles > 0
            or missing_tech > 0
            or unindexed_count > 0
            or len(orphaned) > 0
        )

        return {
            "ok": True,
            "needs_attention": needs_attention,
            "json_exists": idx_info["exists"],
            "json_valid": idx_info["valid"],
            "json_error": idx_info["error"],
            "salvageable_entries": len(idx_info["salvaged"]),
            "mp4_files_on_disk": len(disk_mp4s),
            "indexed_matches": len(matched_map),
            "unindexed_files_count": unindexed_count,
            "orphaned_entries_count": len(orphaned),
            "missing_thumbnails_count": missing_thumbs,
            "raw_filename_titles_count": raw_titles,
            "missing_tech_meta_count": missing_tech,
            "rehydratable_ph_count": rehydratable_ph,
            "ffmpeg_available": bool(_resolve_ffmpeg() and not IS_ANDROID),
        }


def repair_offline_library(options=None):
    """Execute 'I Fucked Up' Library & JSON recovery safely with automatic backup."""
    opts = options or {}
    do_clean_titles = bool(opts.get("clean_titles", True))
    do_probe = bool(opts.get("probe_files", True))
    do_refetch_ph = bool(opts.get("refetch_ph_metadata", True))
    do_title_guess = bool(opts.get("match_by_title_search", False))
    do_gen_thumbs = bool(opts.get("generate_missing_thumbs", True))

    ensure_downloads_dir()
    stats = {
        "backed_up_json": False,
        "fixed_json_syntax": False,
        "salvaged_entries": 0,
        "relinked_orphans": 0,
        "probed_files": 0,
        "cleaned_titles": 0,
        "refetched_from_ph": 0,
        "matched_by_search": 0,
        "generated_local_thumbs": 0,
        "removed_dead_orphans": 0,
        "total_files_indexed": 0,
    }

    with _DOWNLOAD_LOCK:
        idx_info = inspect_downloads_index_raw()
        if idx_info["exists"]:
            backup_path = os.path.join(DOWNLOADS_DIR, "downloads_index.backup.json")
            try:
                shutil.copy2(DOWNLOADS_INDEX_PATH, backup_path)
                stats["backed_up_json"] = True
            except Exception:
                pass
            if not idx_info["valid"]:
                stats["fixed_json_syntax"] = True
                stats["salvaged_entries"] = len(idx_info["salvaged"])

        raw_entries = idx_info["entries"] if idx_info["valid"] else idx_info["salvaged"]
        disk_mp4s = sorted(
            fn
            for fn in os.listdir(DOWNLOADS_DIR)
            if fn.lower().endswith(".mp4") and os.path.isfile(os.path.join(DOWNLOADS_DIR, fn))
        )

        exact_before = {e.get("filename") for e in raw_entries if e.get("filename") in disk_mp4s}
        matched_map, dead_orphans = _match_entries_to_disk_files(raw_entries, disk_mp4s)
        stats["relinked_orphans"] = max(0, len(matched_map) - len(exact_before))
        stats["removed_dead_orphans"] = len(dead_orphans)

    # Work outside _DOWNLOAD_LOCK during network/FFmpeg I/O so streaming & UI stay responsive
    records_by_file = {}
    probe_cache = {}

    for fn in disk_mp4s:
        fpath = os.path.join(DOWNLOADS_DIR, fn)
        st = os.stat(fpath)
        prev = matched_map.get(fn) or {}
        rec = {
            "filename": fn,
            "id": str(prev.get("id") or f"local-{fn}"),
            "title": str(prev.get("title") or ""),
            "quality": int(prev.get("quality") or 0) if str(prev.get("quality") or "").isdigit() else 0,
            "duration": str(prev.get("duration") or ""),
            "thumbnail": "" if _is_thumb_broken_or_empty(prev.get("thumbnail")) else str(prev.get("thumbnail") or ""),
            "uploader": str(prev.get("uploader") or "Offline Library"),
            "uploader_path": str(prev.get("uploader_path") or ""),
            "stars": _normalize_string_list(prev.get("stars")),
            "tags": _normalize_string_list(prev.get("tags")),
            "size_bytes": st.st_size,
            "completed_at": int(prev.get("completed_at") or st.st_mtime),
        }

        # Recover viewkey from filename if missing
        vk = _extract_viewkey_any(rec["id"])
        if not vk:
            m_vk = _VIEWKEY_FILENAME_RE.search(fn)
            if m_vk:
                vk = m_vk.group(1)
                rec["id"] = vk

        need_probe = do_probe and (not rec["duration"] or rec["quality"] <= 0)
        if need_probe or (do_gen_thumbs and not rec["thumbnail"]):
            try:
                pr = _probe_video_file(fpath)
                probe_cache[fn] = pr
                if need_probe:
                    if not rec["duration"] and pr["duration"]:
                        rec["duration"] = pr["duration"]
                    if rec["quality"] <= 0 and pr["quality"] > 0:
                        rec["quality"] = pr["quality"]
                    stats["probed_files"] += 1
            except Exception:
                pass

        if do_clean_titles and _looks_like_raw_filename_title(rec["title"], fn):
            cleaned = _clean_title_from_filename(fn)
            if cleaned and cleaned != rec["title"]:
                rec["title"] = cleaned
                stats["cleaned_titles"] += 1
        elif not rec["title"]:
            rec["title"] = os.path.splitext(fn)[0]

        records_by_file[fn] = rec

    # Re-fetch Pornhub metadata (concurrently via Keep-Alive pool) for entries with PH IDs or optional title search
    if do_refetch_ph or do_title_guess:
        def _enrich_one(fn):
            rec = records_by_file[fn]
            vk = _extract_viewkey_any(rec["id"])
            matched_via_search = False

            if not vk and do_title_guess and (not rec["thumbnail"] or rec["uploader"] == "Offline Library"):
                q_title = _clean_title_from_filename(rec["title"] or fn)
                if len(q_title) >= 4:
                    try:
                        sres = search_videos(query=q_title, ordering="relevant", page=1)
                        cands = (sres or {}).get("videos") or []
                        local_dur = _parse_duration_str_to_sec(rec["duration"])
                        q_tokens = {w for w in re.findall(r"[a-z0-9]{3,}", q_title.lower())}
                        best_cand = None
                        for c in cands[:6]:
                            c_tokens = {w for w in re.findall(r"[a-z0-9]{3,}", (c.get("title") or "").lower())}
                            overlap = len(q_tokens & c_tokens) / max(1, len(q_tokens))
                            c_dur = int(c.get("duration_seconds") or _parse_duration_str_to_sec(c.get("duration")) or 0)
                            dur_close = local_dur > 0 and c_dur > 0 and abs(local_dur - c_dur) <= 8
                            if overlap >= 0.6 or (overlap >= 0.35 and dur_close):
                                best_cand = c
                                break
                        if best_cand and best_cand.get("id"):
                            vk = best_cand["id"]
                            matched_via_search = True
                    except Exception:
                        pass

            if not vk:
                return None

            need_ph = (
                matched_via_search
                or not rec["thumbnail"]
                or _looks_like_raw_filename_title(rec["title"], fn)
                or not rec["stars"]
                or not rec["tags"]
                or rec["uploader"] in ("", "Offline Library")
            )
            if not need_ph or not (do_refetch_ph or matched_via_search):
                return None

            try:
                w = get_video_watch_details(vk)
                vi = w.get("video") or {}
                return (fn, vk, vi, matched_via_search)
            except Exception:
                return None

        with ThreadPoolExecutor(max_workers=4) as pool:
            for res in pool.map(_enrich_one, disk_mp4s):
                if not res:
                    continue
                fn, vk, vi, via_search = res
                rec = records_by_file[fn]
                rec["id"] = vk
                if vi.get("title") and (via_search or _looks_like_raw_filename_title(rec["title"], fn) or rec["title"] == _clean_title_from_filename(fn)):
                    rec["title"] = vi["title"]
                if not rec["thumbnail"] and (vi.get("poster") or vi.get("thumbnail")):
                    rec["thumbnail"] = vi.get("poster") or vi.get("thumbnail")
                if not rec["duration"] and vi.get("duration"):
                    rec["duration"] = vi["duration"]
                if (not rec["uploader"] or rec["uploader"] == "Offline Library") and vi.get("uploader"):
                    rec["uploader"] = vi["uploader"]
                    rec["uploader_path"] = vi.get("uploader_path") or ""
                if not rec["stars"] and vi.get("stars"):
                    rec["stars"] = vi["stars"]
                if not rec["tags"] and (vi.get("tags") or vi.get("categories")):
                    rec["tags"] = _normalize_string_list((vi.get("categories") or []) + (vi.get("tags") or []))
                if via_search:
                    stats["matched_by_search"] += 1
                else:
                    stats["refetched_from_ph"] += 1

    # Generate local frame thumbnails for any videos STILL missing a thumbnail
    if do_gen_thumbs:
        for fn in disk_mp4s:
            rec = records_by_file[fn]
            if not rec["thumbnail"]:
                fpath = os.path.join(DOWNLOADS_DIR, fn)
                dur_s = (probe_cache.get(fn) or {}).get("duration_seconds") or _parse_duration_str_to_sec(rec["duration"])
                th_url = _extract_local_video_thumb(fpath, fn, dur_s)
                if th_url:
                    rec["thumbnail"] = th_url
                    stats["generated_local_thumbs"] += 1

    final_entries = sorted(records_by_file.values(), key=lambda x: x["completed_at"], reverse=True)
    with _DOWNLOAD_LOCK:
        save_downloads_index(final_entries)
    stats["total_files_indexed"] = len(final_entries)

    return {"ok": True, "stats": stats}


# ============================================================================
# DISK-BACKED FAVORITES & CUSTOM VIDEO COLLECTIONS (Downloads/collections.json)
# ============================================================================
_COLLECTIONS_LOCK = threading.Lock()


def _collections_path():
    ensure_downloads_dir()
    return os.path.join(DOWNLOADS_DIR, "collections.json")


def _default_collections():
    now = int(time.time())
    return [
        {"id": "favorites", "name": "Favorites", "builtin": True, "created_at": now, "items": []},
        {"id": "watch_later", "name": "Watch Later", "builtin": True, "created_at": now, "items": []},
    ]


def _load_collections_unlocked():
    p = _collections_path()
    cols = []
    if os.path.isfile(p):
        try:
            with open(p, "r", encoding="utf-8") as f:
                raw = json.load(f)
            if isinstance(raw, list):
                cols = [c for c in raw if isinstance(c, dict) and c.get("id")]
        except Exception:
            cols = []
    by_id = {c["id"]: c for c in cols}
    for d in _default_collections():
        if d["id"] not in by_id:
            cols.insert(0 if d["id"] == "favorites" else 1, d)
        else:
            by_id[d["id"]]["builtin"] = True
            if not isinstance(by_id[d["id"]].get("items"), list):
                by_id[d["id"]]["items"] = []
    for c in cols:
        c["system"] = bool(c.get("builtin"))
        if not isinstance(c.get("items"), list):
            c["items"] = []
    return cols


def _save_collections_unlocked(cols):
    p = _collections_path()
    tmp = p + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(cols, f, ensure_ascii=False, indent=2)
    os.replace(tmp, p)


def list_collections():
    with _COLLECTIONS_LOCK:
        return {"ok": True, "collections": _load_collections_unlocked()}


def create_collection(name):
    clean = str(name or "").strip()[:48]
    if not clean:
        raise ValueError("Collection name cannot be empty")
    with _COLLECTIONS_LOCK:
        cols = _load_collections_unlocked()
        for c in cols:
            if str(c.get("name") or "").lower() == clean.lower():
                return {"ok": True, "collection": c, "collections": cols}
        new_col = {
            "id": f"col_{uuid.uuid4().hex[:8]}",
            "name": clean,
            "builtin": False,
            "system": False,
            "created_at": int(time.time()),
            "items": [],
        }
        cols.append(new_col)
        _save_collections_unlocked(cols)
        return {"ok": True, "collection": new_col, "collections": cols}


def delete_collection(col_id):
    cid = str(col_id or "").strip()
    with _COLLECTIONS_LOCK:
        cols = _load_collections_unlocked()
        target = next((c for c in cols if c.get("id") == cid), None)
        if not target:
            raise ValueError("Collection not found")
        if target.get("builtin"):
            # For built-in Favorites / Watch Later, clear items instead of deleting the shelf
            target["items"] = []
        else:
            cols = [c for c in cols if c.get("id") != cid]
        _save_collections_unlocked(cols)
        return {"ok": True, "collections": cols}


def toggle_collection_item(col_id, item):
    cid = str(col_id or "favorites").strip() or "favorites"
    if not isinstance(item, dict):
        raise ValueError("Invalid video item")
    vid = str(item.get("id") or item.get("filename") or "").strip()
    if not vid:
        raise ValueError("Missing video id")
    with _COLLECTIONS_LOCK:
        cols = _load_collections_unlocked()
        col = next((c for c in cols if c.get("id") == cid), None)
        if not col:
            raise ValueError("Collection not found")
        existing_idx = next((i for i, x in enumerate(col["items"]) if str(x.get("id")) == vid), -1)
        added = False
        if existing_idx >= 0:
            col["items"].pop(existing_idx)
        else:
            entry = {
                "id": vid,
                "filename": str(item.get("filename") or ""),
                "is_local": bool(item.get("is_local") or str(vid).startswith("local-")),
                "title": str(item.get("title") or "Untitled")[:200],
                "thumbnail": str(item.get("thumbnail") or item.get("poster") or ""),
                "preview_video": str(item.get("preview_video") or ""),
                "duration": str(item.get("duration") or ""),
                "duration_seconds": _safe_int(item.get("duration_seconds"), 0, 0),
                "quality": _safe_int(item.get("quality"), 0, 0),
                "views": _safe_int(item.get("views"), 0, 0),
                "views_text": str(item.get("views_text") or ""),
                "likes": _safe_int(item.get("likes"), 0, 0),
                "rating_percent": float(item.get("rating_percent") or 0),
                "uploader": str(item.get("uploader") or ""),
                "uploader_path": str(item.get("uploader_path") or ""),
                "uploader_verified": bool(item.get("uploader_verified")),
                "stars": list(item.get("stars") or [])[:6],
                "tags": list(item.get("tags") or [])[:8],
                "saved_at": int(time.time()),
            }
            col["items"].insert(0, entry)
            added = True
        _save_collections_unlocked(cols)
        return {"ok": True, "collection_id": cid, "video_id": vid, "added": added, "collections": cols}


# ============================================================================
# ANONYMOUS UID SUPPORT CHAT & "PH-EXPLORER OFFICIAL" DEV CONSOLE (OPTION B)
# ============================================================================
_SUPPORT_LOCK = threading.Lock()
_UID_ALPHABET = "23456789ABCDEFGHJKLMNPQRSTUVWXYZ"
_UID_VALID_RE = re.compile(r"^PHE-[A-Z2-9]{4}-[A-Z2-9]{4}$")


def _support_config_path():
    ensure_downloads_dir()
    return os.path.join(DOWNLOADS_DIR, "uid_support.json")


def _official_admin_key():
    """Read local git-ignored Official Admin key (only exists on the creator's PC)."""
    if IS_ANDROID:
        return ""
    kp = os.path.join(TOOLS_DIR, "official_admin.key")
    if not os.path.isfile(kp):
        return ""
    try:
        with open(kp, "r", encoding="utf-8") as f:
            val = f.read().strip()
        return val if len(val) >= 32 else ""
    except Exception:
        return ""


def _active_support_relay_url(cfg=None):
    if cfg and cfg.get("relay_url"):
        return str(cfg["relay_url"]).strip().rstrip("/")
    return SUPPORT_RELAY_URL


def _platform_label():
    if IS_ANDROID:
        return "Android"
    if os.name == "nt":
        return "Windows"
    if sys.platform == "darwin":
        return "macOS"
    return "Linux"


def _load_support_config():
    p = _support_config_path()
    default_cfg = {"enabled": False, "uid": "", "inbox_secret": "", "relay_url": "", "pending_burns": []}
    if not os.path.isfile(p):
        return default_cfg
    try:
        with open(p, "r", encoding="utf-8") as f:
            d = json.load(f)
        if not isinstance(d, dict):
            return default_cfg
        burns = [
            b for b in (d.get("pending_burns") or [])
            if isinstance(b, dict) and b.get("uid") and b.get("inbox_secret")
        ][:12]
        return {
            "enabled": bool(d.get("enabled", False)),
            "uid": str(d.get("uid") or "").strip().upper(),
            "inbox_secret": str(d.get("inbox_secret") or "").strip(),
            "relay_url": str(d.get("relay_url") or "").strip(),
            "pending_burns": burns,
        }
    except Exception:
        return default_cfg


def _save_support_config(cfg):
    p = _support_config_path()
    tmp = p + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(cfg, f, ensure_ascii=False, indent=2)
    os.replace(tmp, p)


def _generate_uid_and_secret():
    part1 = "".join(secrets.choice(_UID_ALPHABET) for _ in range(4))
    part2 = "".join(secrets.choice(_UID_ALPHABET) for _ in range(4))
    return f"PHE-{part1}-{part2}", secrets.token_hex(32)


def _relay_json(method, rel_path, body=None, extra_headers=None, timeout=10, cfg=None):
    base = _active_support_relay_url(cfg)
    if not base:
        raise RuntimeError("Support relay server URL is not configured yet")
    url = base + rel_path
    hdrs = {
        "User-Agent": USER_AGENT,
        "Accept": "application/json",
    }
    data_bytes = None
    if body is not None:
        data_bytes = json.dumps(body, ensure_ascii=False).encode("utf-8")
        hdrs["Content-Type"] = "application/json; charset=utf-8"
    if extra_headers:
        hdrs.update(extra_headers)

    req = urllib.request.Request(url, data=data_bytes, headers=hdrs, method=method)
    px_op = _get_system_proxy_opener()
    try:
        if px_op is not None:
            with px_op.open(req, timeout=timeout) as resp:
                raw = resp.read().decode("utf-8", "ignore")
                return json.loads(raw) if raw else {}, resp.status
        with urllib.request.urlopen(req, timeout=timeout, context=_SSL_CTX) as resp:
            raw = resp.read().decode("utf-8", "ignore")
            return json.loads(raw) if raw else {}, resp.status
    except urllib.error.HTTPError as exc:
        err_body = ""
        try:
            err_body = exc.read().decode("utf-8", "ignore")
            parsed = json.loads(err_body)
            return parsed, exc.code
        except Exception:
            return {"error": err_body or f"Relay HTTP {exc.code}"}, exc.code


def _try_burn_or_queue_unlocked(cfg, uid_to_burn, sec_to_burn):
    """Attempt immediate D1 burn; if offline, queue in pending_burns so no remote mailbox stays orphaned."""
    if not uid_to_burn or not sec_to_burn:
        return
    burns = list(cfg.get("pending_burns") or [])
    if _active_support_relay_url(cfg):
        try:
            _, st = _relay_json(
                "POST",
                "/v1/user/burn",
                body={"uid": uid_to_burn},
                extra_headers={"X-Inbox-Secret": sec_to_burn},
                timeout=6,
                cfg=cfg,
            )
            if st < 500:
                return
        except Exception:
            pass
    if not any(b.get("uid") == uid_to_burn for b in burns):
        burns.append({"uid": uid_to_burn, "inbox_secret": sec_to_burn})
    cfg["pending_burns"] = burns[-12:]


def _flush_pending_burns_if_any():
    with _SUPPORT_LOCK:
        cfg = _load_support_config()
        burns = list(cfg.get("pending_burns") or [])
    if not burns or not _active_support_relay_url(cfg):
        return
    remaining = []
    for b in burns:
        try:
            _, st = _relay_json(
                "POST",
                "/v1/user/burn",
                body={"uid": b["uid"]},
                extra_headers={"X-Inbox-Secret": b["inbox_secret"]},
                timeout=5,
                cfg=cfg,
            )
            if st >= 500:
                remaining.append(b)
        except Exception:
            remaining.append(b)
    if len(remaining) != len(burns):
        with _SUPPORT_LOCK:
            cur = _load_support_config()
            rem_uids = {x["uid"] for x in remaining}
            cur["pending_burns"] = [x for x in (cur.get("pending_burns") or []) if x.get("uid") in rem_uids]
            _save_support_config(cur)


def get_support_status():
    _flush_pending_burns_if_any()
    with _SUPPORT_LOCK:
        cfg = _load_support_config()
    admin_key = _official_admin_key()
    is_master = bool(admin_key)
    is_agent = False
    relay_ok = bool(_active_support_relay_url(cfg))
    enabled = bool(cfg.get("enabled") and cfg.get("uid") and cfg.get("inbox_secret"))

    unread_user = 0
    unread_admin = 0
    broadcast_obj = None

    def _poll_user():
        res, st = _relay_json(
            "POST",
            "/v1/register",
            body={
                "uid": cfg["uid"],
                "inbox_secret": cfg["inbox_secret"],
                "platform": _platform_label(),
                "app_version": APP_VERSION,
            },
            timeout=7,
            cfg=cfg,
        )
        if st == 200:
            return (
                int(res.get("unread_count") or 0),
                bool(res.get("is_support_agent")),
                int(res.get("unread_admin") or 0),
                res.get("broadcast"),
            )
        return (0, False, 0, None)

    def _poll_admin():
        res_a, st_a = _relay_json(
            "GET",
            "/v1/admin/threads",
            extra_headers={"Authorization": f"Bearer {admin_key}"},
            timeout=7,
            cfg=cfg,
        )
        return (int(res_a.get("total_unread") or 0), res_a.get("broadcast")) if st_a == 200 else (0, None)

    if relay_ok and enabled and is_master:
        with ThreadPoolExecutor(max_workers=2) as pool:
            fu = pool.submit(_poll_user)
            fa = pool.submit(_poll_admin)
            try:
                unread_user, is_agent, _, bc1 = fu.result()
                if bc1:
                    broadcast_obj = bc1
            except Exception:
                pass
            try:
                unread_admin, bc2 = fa.result()
                if bc2:
                    broadcast_obj = bc2
            except Exception:
                pass
    elif relay_ok and enabled:
        try:
            unread_user, is_agent, ag_unread, broadcast_obj = _poll_user()
            if is_agent:
                unread_admin = ag_unread
        except Exception:
            pass
    elif relay_ok and is_master:
        try:
            unread_admin, broadcast_obj = _poll_admin()
        except Exception:
            pass
    elif relay_ok:
        # Lightweight 5-min cached check for Official Broadcast announcements (zero UID created)
        cached_bc = cache_get("support_public_broadcast", ttl=300)
        if cached_bc is not None:
            broadcast_obj = cached_bc.get("broadcast")
        else:
            try:
                res_b, st_b = _relay_json("GET", "/v1/broadcast", timeout=4, cfg=cfg)
                if st_b == 200:
                    broadcast_obj = res_b.get("broadcast")
                    cache_set("support_public_broadcast", {"broadcast": broadcast_obj})
            except Exception:
                cache_set("support_public_broadcast", {"broadcast": None})

    return {
        "ok": True,
        "enabled": enabled,
        "uid": cfg["uid"] if enabled else "",
        "is_official_admin": bool(is_master or is_agent),
        "is_master_admin": is_master,
        "is_support_agent": is_agent,
        "relay_configured": relay_ok,
        "unread_user": unread_user,
        "unread_admin": unread_admin,
        "broadcast": broadcast_obj,
    }


def set_support_enabled(enable_flag):
    with _SUPPORT_LOCK:
        cfg = _load_support_config()
        if not enable_flag:
            _try_burn_or_queue_unlocked(cfg, cfg.get("uid"), cfg.get("inbox_secret"))
            new_cfg = {
                "enabled": False,
                "uid": "",
                "inbox_secret": "",
                "relay_url": cfg.get("relay_url", ""),
                "pending_burns": cfg.get("pending_burns", []),
            }
            _save_support_config(new_cfg)
            return {"ok": True, "enabled": False, "uid": ""}

        # Enable: generate fresh UID if none stored, and register on relay
        for _ in range(4):
            uid = cfg.get("uid") if _UID_VALID_RE.match(cfg.get("uid") or "") else ""
            sec = cfg.get("inbox_secret") if len(cfg.get("inbox_secret") or "") >= 32 else ""
            if not uid or not sec:
                uid, sec = _generate_uid_and_secret()

            if _active_support_relay_url(cfg):
                res, st = _relay_json(
                    "POST",
                    "/v1/register",
                    body={
                        "uid": uid,
                        "inbox_secret": sec,
                        "platform": _platform_label(),
                        "app_version": APP_VERSION,
                    },
                    timeout=10,
                    cfg=cfg,
                )
                if st == 409:
                    cfg["uid"], cfg["inbox_secret"] = "", ""
                    continue
                if st >= 400:
                    raise RuntimeError(res.get("error") or f"Relay error {st}")

            new_cfg = {
                "enabled": True,
                "uid": uid,
                "inbox_secret": sec,
                "relay_url": cfg.get("relay_url", ""),
                "pending_burns": cfg.get("pending_burns", []),
            }
            _save_support_config(new_cfg)
            return {"ok": True, "enabled": True, "uid": uid}

    raise RuntimeError("Could not allocate a unique UID — please try again")


def rotate_support_uid():
    """'Change My UID': permanently burns the old UID & messages on the relay and issues a brand-new UID."""
    with _SUPPORT_LOCK:
        cfg = _load_support_config()
        _try_burn_or_queue_unlocked(cfg, cfg.get("uid"), cfg.get("inbox_secret"))

        for _ in range(4):
            new_uid, new_sec = _generate_uid_and_secret()
            if _active_support_relay_url(cfg):
                res, st = _relay_json(
                    "POST",
                    "/v1/register",
                    body={
                        "uid": new_uid,
                        "inbox_secret": new_sec,
                        "platform": _platform_label(),
                        "app_version": APP_VERSION,
                    },
                    timeout=10,
                    cfg=cfg,
                )
                if st == 409:
                    continue
                if st >= 400:
                    raise RuntimeError(res.get("error") or f"Relay error {st}")
            new_cfg = {
                "enabled": True,
                "uid": new_uid,
                "inbox_secret": new_sec,
                "relay_url": cfg.get("relay_url", ""),
                "pending_burns": cfg.get("pending_burns", []),
            }
            _save_support_config(new_cfg)
            return {"ok": True, "enabled": True, "uid": new_uid}

    raise RuntimeError("Could not rotate UID")


def get_support_user_messages(mark_read=False, after_id=0):
    cfg = _load_support_config()
    if not cfg.get("enabled") or not cfg.get("uid") or not cfg.get("inbox_secret"):
        return {"ok": True, "enabled": False, "uid": "", "unread_count": 0, "messages": []}
    aid = max(0, _safe_int(after_id, 0, 0))
    q = f"/v1/user/messages?uid={urllib.parse.quote(cfg['uid'])}&mark_read={'1' if mark_read else '0'}&after_id={aid}"
    res, st = _relay_json(
        "GET",
        q,
        extra_headers={"X-Inbox-Secret": cfg["inbox_secret"]},
        timeout=10,
        cfg=cfg,
    )
    if st == 401:
        _relay_json(
            "POST",
            "/v1/register",
            body={
                "uid": cfg["uid"],
                "inbox_secret": cfg["inbox_secret"],
                "platform": _platform_label(),
                "app_version": APP_VERSION,
            },
            timeout=8,
            cfg=cfg,
        )
        res, st = _relay_json(
            "GET",
            q,
            extra_headers={"X-Inbox-Secret": cfg["inbox_secret"]},
            timeout=10,
            cfg=cfg,
        )
    if st >= 400:
        raise RuntimeError(res.get("error") or f"Relay error {st}")
    return {
        "ok": True,
        "enabled": True,
        "uid": cfg["uid"],
        "incremental": bool(res.get("incremental")),
        "unread_count": int(res.get("unread_count") or 0),
        "messages": res.get("messages") or [],
        "broadcast": res.get("broadcast"),
    }


def send_support_user_message(text):
    cfg = _load_support_config()
    if not cfg.get("enabled") or not cfg.get("uid") or not cfg.get("inbox_secret"):
        raise RuntimeError("UID Messaging is currently disabled")
    msg_txt = str(text or "").strip()
    if not msg_txt:
        raise ValueError("Message cannot be empty")
    res, st = _relay_json(
        "POST",
        "/v1/user/send",
        body={
            "uid": cfg["uid"],
            "body": msg_txt,
            "platform": _platform_label(),
            "app_version": APP_VERSION,
        },
        extra_headers={"X-Inbox-Secret": cfg["inbox_secret"]},
        timeout=10,
        cfg=cfg,
    )
    if st >= 400:
        raise RuntimeError(res.get("error") or f"Relay error {st}")
    return res


def _require_staff_headers(cfg=None, require_master=False):
    ak = _official_admin_key()
    if ak:
        return {"Authorization": f"Bearer {ak}"}
    if require_master:
        raise PermissionError("Only the Master Owner machine can perform this action")
    c = cfg or _load_support_config()
    if c.get("enabled") and c.get("uid") and len(c.get("inbox_secret") or "") >= 32:
        return {
            "X-Agent-Uid": c["uid"],
            "X-Inbox-Secret": c["inbox_secret"],
        }
    raise PermissionError("Official Admin or Support Agent credentials not present on this device")


def admin_list_support_threads(filter_mode="open"):
    cfg = _load_support_config()
    res, st = _relay_json("GET", "/v1/admin/threads", extra_headers=_require_staff_headers(cfg), timeout=10, cfg=cfg)
    if st == 403:
        raise PermissionError(res.get("error") or "Forbidden")
    if st >= 400:
        raise RuntimeError(res.get("error") or f"Relay error {st}")
    all_threads = list(res.get("threads") or [])
    for t in all_threads:
        if isinstance(t, dict) and "note" not in t:
            t["note"] = t.get("admin_note") or ""
    fmode = str(filter_mode or "open").strip().lower()
    if fmode == "unread":
        res["threads"] = [t for t in all_threads if int(t.get("unread_count") or 0) > 0]
    elif fmode == "archived":
        res["threads"] = [t for t in all_threads if bool(t.get("archived"))]
    elif fmode == "open":
        res["threads"] = [t for t in all_threads if not bool(t.get("archived"))]
    else:
        res["threads"] = all_threads
    return res


def admin_get_support_thread(uid, mark_read=True, after_id=0):
    cfg = _load_support_config()
    clean_uid = str(uid or "").strip().upper()
    if not _UID_VALID_RE.match(clean_uid):
        raise ValueError("Invalid UID format (expected PHE-XXXX-XXXX)")
    aid = max(0, _safe_int(after_id, 0, 0))
    q = f"/v1/admin/thread?uid={urllib.parse.quote(clean_uid)}&mark_read={'1' if mark_read else '0'}&after_id={aid}"
    res, st = _relay_json("GET", q, extra_headers=_require_staff_headers(cfg), timeout=10, cfg=cfg)
    if st == 403:
        raise PermissionError(res.get("error") or "Forbidden")
    if st >= 400:
        raise RuntimeError(res.get("error") or f"Relay error {st}")
    if isinstance(res.get("meta"), dict) and "note" not in res["meta"]:
        res["meta"]["note"] = res["meta"].get("admin_note") or ""
    return res


def admin_send_support_message(to_uid, body):
    cfg = _load_support_config()
    clean_uid = str(to_uid or "").strip().upper()
    if not _UID_VALID_RE.match(clean_uid):
        raise ValueError("Invalid UID format (expected PHE-XXXX-XXXX)")
    res, st = _relay_json(
        "POST",
        "/v1/admin/send",
        body={"to_uid": clean_uid, "body": str(body or "").strip()},
        extra_headers=_require_staff_headers(cfg),
        timeout=10,
        cfg=cfg,
    )
    if st == 403:
        raise PermissionError(res.get("error") or "Forbidden")
    if st >= 400:
        raise RuntimeError(res.get("error") or f"Relay error {st}")
    return res


def admin_update_thread_meta(payload):
    cfg = _load_support_config()
    clean_uid = str(payload.get("uid") or "").strip().upper()
    if not _UID_VALID_RE.match(clean_uid):
        raise ValueError("Invalid UID format (expected PHE-XXXX-XXXX)")
    body = {"uid": clean_uid}
    if "archived" in payload:
        body["archived"] = bool(payload["archived"])
    if "admin_note" in payload:
        body["admin_note"] = str(payload.get("admin_note") or "")[:500]
    elif "note" in payload:
        body["admin_note"] = str(payload.get("note") or "")[:500]
    res, st = _relay_json(
        "POST",
        "/v1/admin/thread_meta",
        body=body,
        extra_headers=_require_staff_headers(cfg),
        timeout=10,
        cfg=cfg,
    )
    if st == 403:
        raise PermissionError(res.get("error") or "Forbidden")
    if st >= 400:
        raise RuntimeError(res.get("error") or f"Relay error {st}")
    return res


def admin_set_support_agent(payload):
    cfg = _load_support_config()
    clean_uid = str(payload.get("uid") or "").strip().upper()
    if not _UID_VALID_RE.match(clean_uid):
        raise ValueError("Invalid UID format (expected PHE-XXXX-XXXX)")
    res, st = _relay_json(
        "POST",
        "/v1/admin/set_agent",
        body={"uid": clean_uid, "is_agent": bool(payload.get("is_agent"))},
        extra_headers=_require_staff_headers(cfg, require_master=True),
        timeout=10,
        cfg=cfg,
    )
    if st == 403:
        raise PermissionError(res.get("error") or "Forbidden")
    if st >= 400:
        raise RuntimeError(res.get("error") or f"Relay error {st}")
    return res


_BROADCAST_IMG_CACHE = {"ts_key": "", "ctype": "image/jpeg", "bytes": b""}


def get_support_broadcast_image(ts_key=""):
    cfg = _load_support_config()
    base = _active_support_relay_url(cfg)
    if not base:
        raise FileNotFoundError("Support relay not configured")
    clean_ts = str(ts_key or "").strip()
    if clean_ts and _BROADCAST_IMG_CACHE.get("ts_key") == clean_ts and _BROADCAST_IMG_CACHE.get("bytes"):
        return _BROADCAST_IMG_CACHE["bytes"], _BROADCAST_IMG_CACHE["ctype"]

    url = f"{base}/v1/broadcast/image" + (f"?t={urllib.parse.quote(clean_ts)}" if clean_ts else "")
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT}, method="GET")
    px_op = _get_system_proxy_opener()
    if px_op is not None:
        with px_op.open(req, timeout=12) as resp:
            raw = resp.read()
            ctype = resp.headers.get("Content-Type") or "image/jpeg"
    else:
        with urllib.request.urlopen(req, timeout=12, context=_SSL_CTX) as resp:
            raw = resp.read()
            ctype = resp.headers.get("Content-Type") or "image/jpeg"
    if clean_ts and len(raw) <= 1024 * 1024:
        _BROADCAST_IMG_CACHE["ts_key"] = clean_ts
        _BROADCAST_IMG_CACHE["ctype"] = ctype
        _BROADCAST_IMG_CACHE["bytes"] = raw
    return raw, ctype


def admin_set_broadcast(payload):
    cfg = _load_support_config()
    raw_img = str(payload.get("image_data") or "").strip()
    if len(raw_img) > 950000:
        raise ValueError("Broadcast image too large (max ~700 KB compressed)")
    body = {
        "message": str(payload.get("message") or "").strip()[:600],
        "level": str(payload.get("level") or "info").lower(),
        "image_data": raw_img,
    }
    res, st = _relay_json(
        "POST",
        "/v1/admin/broadcast",
        body=body,
        extra_headers=_require_staff_headers(cfg, require_master=True),
        timeout=18,
        cfg=cfg,
    )
    if st == 403:
        raise PermissionError(res.get("error") or "Forbidden")
    if st >= 400:
        raise RuntimeError(res.get("error") or f"Relay error {st}")
    _BROADCAST_IMG_CACHE["ts_key"] = ""
    _BROADCAST_IMG_CACHE["bytes"] = b""
    cache_set("support_public_broadcast", {"broadcast": res.get("broadcast")})
    return res


def admin_delete_support_thread(uid):
    cfg = _load_support_config()
    clean_uid = str(uid or "").strip().upper()
    res, st = _relay_json(
        "POST",
        "/v1/admin/delete_thread",
        body={"uid": clean_uid},
        extra_headers=_require_staff_headers(cfg, require_master=True),
        timeout=10,
        cfg=cfg,
    )
    if st == 403:
        raise PermissionError(res.get("error") or "Forbidden")
    if st >= 400:
        raise RuntimeError(res.get("error") or f"Relay error {st}")
    return res


# ============================================================================
# SUBTITLES v2 (PC BETA): PORNHUB CAPTIONS + SILERO VAD + WHISPER SMALL/BASE
# ============================================================================
TOOLS_DIR = os.path.join(DATA_DIR, "tools")
FFMPEG_EXE = os.path.join(TOOLS_DIR, "ffmpeg.exe" if os.name == "nt" else "ffmpeg")
WHISPER_CLI = os.path.join(TOOLS_DIR, "whisper", "whisper-cli.exe" if os.name == "nt" else "whisper-cli")
VAD_MODEL_PATH = os.path.join(TOOLS_DIR, "models", "ggml-silero-v5.1.2.bin")
WHISPER_MODELS = {
    "tiny": os.path.join(TOOLS_DIR, "models", "ggml-tiny.en-q5_1.bin"),
    "base": os.path.join(TOOLS_DIR, "models", "ggml-base.en-q5_1.bin"),
    "small": os.path.join(TOOLS_DIR, "models", "ggml-small.en-q5_1.bin"),
    "multi_small": os.path.join(TOOLS_DIR, "models", "ggml-small-q5_1.bin"),
    "multi_base": os.path.join(TOOLS_DIR, "models", "ggml-base-q5_1.bin"),
}
WHISPER_MODES = ("tiny", "base", "small", "multi", "translate")
AI_LOCAL_WINDOW = 26.0
AI_HLS_MIN_WINDOW = 22.0
_WHISPER_LOCK = threading.Lock()
_AI_SUBS_CACHE = {}
_AI_LAST_PROMPT = {}  # (stream_id, model) -> last clean spoken line
_HLS_PLAN_CACHE = {}
_SUB_JUNK = {
    "",
    "[blank_audio]",
    "[silence]",
    "(silence)",
    "[ silence ]",
    "[no speech]",
    "(no speech)",
    "[music]",
    "(music)",
    "[applause]",
    "[laughter]",
}
_HALLUCINATION_RE = re.compile(
    r"^(?:"
    r"thanks?\s+(?:you\s+)?(?:so\s+much\s+|very\s+much\s+)?for\s+watching[!.,\s]*|"
    r"(?:please\s+)?(?:like\s+and\s+)?subscribe[!.,\s]*|"
    r"don'?t\s+forget\s+to\s+(?:like\s+and\s+)?subscribe[!.,\s]*|"
    r"subtitles?\s+(?:by|created\s+by|provided\s+by)\b.*|"
    r"transcribed\s+by\b.*|"
    r".*\bamara\.org\b.*|"
    r"copyright\s+\d{4}\b.*"
    r")$",
    re.I,
)
_NONSPEECH_TAG_RE = re.compile(
    r"(?:\[\s*(?:music|applause|laughter|singing|sighs?|groans?|panting|silence|blank_audio|inaudible)[^\]]*\]"
    r"|\(\s*(?:music|applause|laughter|singing|sighs?|groans?|panting|silence|inaudible)[^)]*\)"
    r"|[♪♫♬♩]+)",
    re.I,
)


def _resolve_ffmpeg():
    if os.path.isfile(FFMPEG_EXE):
        return FFMPEG_EXE
    return shutil.which("ffmpeg") or ""


def _resolve_whisper_cli():
    if os.path.isfile(WHISPER_CLI):
        return WHISPER_CLI
    return shutil.which("whisper-cli") or ""


def ai_tools_ready():
    if IS_ANDROID:
        return False
    return bool(
        _resolve_ffmpeg()
        and _resolve_whisper_cli()
        and any(os.path.isfile(p) for p in WHISPER_MODELS.values())
    )


def available_ai_modes():
    if not ai_tools_ready():
        return []
    modes = []
    if os.path.isfile(WHISPER_MODELS["tiny"]):
        modes.append("tiny")
    if os.path.isfile(WHISPER_MODELS["base"]):
        modes.append("base")
    if os.path.isfile(WHISPER_MODELS["small"]):
        modes.append("small")
    if os.path.isfile(WHISPER_MODELS["multi_small"]) or os.path.isfile(WHISPER_MODELS["multi_base"]):
        modes.extend(["multi", "translate"])
    return modes


def _pick_whisper_model_and_flags(mode_key):
    if mode_key == "tiny":
        m = WHISPER_MODELS["tiny"] if os.path.isfile(WHISPER_MODELS["tiny"]) else WHISPER_MODELS["base"]
        return m, ["-bs", "2", "-bo", "2"]
    if mode_key == "small":
        m = WHISPER_MODELS["small"] if os.path.isfile(WHISPER_MODELS["small"]) else WHISPER_MODELS["base"]
        return m, ["-bs", "2", "-bo", "2"]
    if mode_key in ("multi", "translate"):
        m = (
            WHISPER_MODELS["multi_small"]
            if os.path.isfile(WHISPER_MODELS["multi_small"])
            else WHISPER_MODELS["multi_base"]
        )
        flags = ["-bs", "2", "-bo", "2", "-l", "auto"]
        if mode_key == "translate":
            flags.append("-tr")
        return m, flags
    # Default: "base" (EN Accurate)
    m = WHISPER_MODELS["base"] if os.path.isfile(WHISPER_MODELS["base"]) else WHISPER_MODELS["small"]
    return m, ["-bs", "3", "-bo", "3"]


def _quiet_subprocess_kwargs():
    kw = {"stdout": subprocess.PIPE, "stderr": subprocess.PIPE}
    if os.name == "nt":
        # Hidden window + below-normal priority so video playback stays smooth
        kw["creationflags"] = getattr(subprocess, "CREATE_NO_WINDOW", 0) | getattr(
            subprocess, "BELOW_NORMAL_PRIORITY_CLASS", 0
        )
    return kw


def _sub_ts_to_sec(ts):
    m = re.match(r"(?:(\d+):)?(\d+):(\d+)(?:[,.](\d+))?", ts.strip())
    if not m:
        return 0.0
    h, mi, s, frac = m.groups()
    val = int(h or 0) * 3600 + int(mi) * 60 + int(s)
    if frac:
        val += int(frac) / (10 ** len(frac))
    return float(val)


def parse_srt_or_vtt(text):
    text = (text or "").replace("\ufeff", "").replace("\r", "")
    cues = []
    for block in re.split(r"\n\s*\n", text):
        lines = [l for l in block.split("\n") if l.strip()]
        for i, line in enumerate(lines):
            if "-->" in line:
                a, b = line.split("-->", 1)
                b = b.strip().split(" ")[0]
                body = "\n".join(lines[i + 1:])
                body = html_lib.unescape(re.sub(r"<[^>]+>", "", body)).strip()
                if body:
                    st, en = _sub_ts_to_sec(a), _sub_ts_to_sec(b)
                    cues.append({"start": round(st, 3), "end": round(max(en, st + 0.5), 3), "text": body})
                break
    cues.sort(key=lambda c: c["start"])
    return cues


def get_ph_subtitles(vkey):
    vkey = (vkey or "").strip()
    if not vkey:
        return {"available": False, "cues": []}
    ck = f"phsubs:{vkey}"
    cached = cache_get(ck, ttl=3600)
    if cached is not None:
        return cached

    w = get_video_watch_details(vkey)
    cc_path = w.get("_cc_path") or ""
    if not cc_path:
        res = {"available": False, "cues": []}
        cache_set(ck, res)
        return res

    url = urllib.parse.urljoin("https://www.pornhub.com/", cc_path)
    raw = http_get_text(
        url,
        timeout=12,
        extra_headers={"Referer": f"https://www.pornhub.com/view_video.php?viewkey={vkey}"},
    )
    cues = parse_srt_or_vtt(raw)
    res = {"available": bool(cues), "source": "pornhub", "label": "English (Pornhub)", "cues": cues}
    cache_set(ck, res)
    return res


def _fetch_media_bytes(url, retries=2):
    raw, _ = ka_fetch_bytes(
        url,
        headers={"Referer": "https://www.pornhub.com/"},
        timeout=18,
        retries=retries,
    )
    return raw


def get_hls_audio_plan(vkey, force=False):
    """Lowest-quality HLS rendition -> list of timed segments (audio is identical across qualities)."""
    ent = _HLS_PLAN_CACHE.get(vkey)
    if ent and not force and time.time() - ent["ts"] < 1200:
        return ent
    if force:
        _CACHE.pop(f"watch:{vkey}", None)

    w = get_video_watch_details(vkey)
    hls = w["streams"].get("hls") or []
    if not hls:
        raise RuntimeError("No HLS stream available for audio extraction")
    master = urllib.parse.parse_qs(urllib.parse.urlsplit(hls[-1]["url"]).query)["url"][0]
    hdrs = {"Referer": "https://www.pornhub.com/"}
    mt = http_get_text(master, timeout=12, extra_headers=hdrs)

    child, ct = master, mt
    if "#EXTINF" not in mt:
        rel = [l.strip() for l in mt.splitlines() if l.strip() and not l.startswith("#")]
        if not rel:
            raise RuntimeError("Empty HLS master playlist")
        child = urllib.parse.urljoin(master, rel[0])
        ct = http_get_text(child, timeout=12, extra_headers=hdrs)

    init_m = re.search(r'#EXT-X-MAP:URI="([^"]+)"', ct)
    init_url = urllib.parse.urljoin(child, init_m.group(1)) if init_m else None

    segs, t, pending = [], 0.0, None
    for ln in ct.splitlines():
        ln = ln.strip()
        if ln.startswith("#EXTINF:"):
            try:
                pending = float(ln[8:].split(",")[0])
            except ValueError:
                pending = None
        elif ln and not ln.startswith("#") and pending is not None:
            segs.append({"start": t, "end": t + pending, "url": urllib.parse.urljoin(child, ln)})
            t += pending
            pending = None

    if not segs:
        raise RuntimeError("No HLS segments found")
    ent = {"ts": time.time(), "init": init_url, "segments": segs, "duration": t}
    _HLS_PLAN_CACHE[vkey] = ent
    return ent


def _run_cancellable_subprocess(cmd, timeout=240, cancel_check=None):
    """Run FFmpeg or Whisper subprocess and kill it immediately if the client seeks away / aborts."""
    proc = subprocess.Popen(cmd, **_quiet_subprocess_kwargs())
    deadline = time.time() + timeout
    while True:
        ret = proc.poll()
        if ret is not None:
            out_b, err_b = proc.communicate()
            return ret, out_b or b"", err_b or b""
        if cancel_check and cancel_check():
            try:
                proc.kill()
                proc.communicate(timeout=2)
            except Exception:
                pass
            raise ConnectionAbortedError("Subtitle request cancelled by client")
        if time.time() > deadline:
            try:
                proc.kill()
                proc.communicate(timeout=2)
            except Exception:
                pass
            raise subprocess.TimeoutExpired(cmd, timeout)
        time.sleep(0.20)


def _run_whisper(wav_path, mode_key, out_prefix, prev_prompt="", cancel_check=None):
    whisper_bin = _resolve_whisper_cli()
    if not whisper_bin:
        raise RuntimeError("whisper-cli not found. Run python setup_ai.py first.")
    model_path, extra_flags = _pick_whisper_model_and_flags(mode_key)
    if not model_path or not os.path.isfile(model_path):
        fallback_models = [p for p in WHISPER_MODELS.values() if os.path.isfile(p)]
        if not fallback_models or mode_key in ("multi", "translate"):
            raise RuntimeError("Required Whisper model missing — run setup_ai.bat (or python setup_ai.py) once.")
        model_path = fallback_models[0]

    # Use physical core count (~half logical threads on SMT CPUs) to avoid OpenBLAS hyperthread contention
    threads = max(2, min(6, (os.cpu_count() or 4) // 2))
    cmd = [
        whisper_bin,
        "-m", model_path,
        "-f", wav_path,
        "-t", str(threads),
        "-mc", "64",
        "-nth", "0.58",
        "-et", "2.20",
        "-lpt", "-0.85",
        "-sns",
        "-ojf",
        "-of", out_prefix,
        "-np",
        "-ml", "48",
        "-sow",
    ] + extra_flags

    if os.path.isfile(VAD_MODEL_PATH):
        cmd.extend([
            "--vad",
            "-vm", VAD_MODEL_PATH,
            "-vt", "0.50",
            "-vspd", "250",
            "-vsd", "250",
            "-vmsd", "7.5",
            "-vp", "120",
        ])

    clean_prompt = re.sub(r"\s+", " ", (prev_prompt or "")).strip()
    if clean_prompt:
        cmd.extend(["--prompt", clean_prompt[-140:]])

    rc, _, err_b = _run_cancellable_subprocess(cmd, timeout=240, cancel_check=cancel_check)
    if rc != 0:
        raise RuntimeError("Whisper failed: " + err_b.decode("utf-8", "ignore")[-300:])
    with open(out_prefix + ".json", "r", encoding="utf-8", errors="ignore") as f:
        data = json.load(f)
    return data.get("transcription") or []


def _decode_to_wav(src_args, wav_path, cancel_check=None):
    ffmpeg_bin = _resolve_ffmpeg()
    if not ffmpeg_bin:
        raise RuntimeError("ffmpeg not found. Run python setup_ai.py first.")
    # Bandpass (85Hz-7.8kHz) + gentle dynamic speech normalization cuts rumble/music & clarifies quiet speech
    cmd = [ffmpeg_bin, "-y", "-loglevel", "error"] + src_args + [
        "-vn",
        "-af", "highpass=f=85,lowpass=f=7800,dynaudnorm=f=150:g=11",
        "-ar", "16000",
        "-ac", "1",
        "-c:a", "pcm_s16le",
        wav_path,
    ]
    rc, _, err_b = _run_cancellable_subprocess(cmd, timeout=120, cancel_check=cancel_check)
    if rc != 0 or not os.path.isfile(wav_path):
        raise RuntimeError("FFmpeg audio decode failed: " + err_b.decode("utf-8", "ignore")[-300:])
    return max(0.0, (os.path.getsize(wav_path) - 44) / 32000.0)


def _clean_whisper_cues(trans, offset, window_end, min_keep_start=0.0):
    cues, last_txt = [], None
    for seg in trans:
        raw_txt = _NONSPEECH_TAG_RE.sub(" ", seg.get("text") or "")
        txt = re.sub(r"\s+", " ", raw_txt).strip(" -–—♪♫")
        low = txt.lower().strip()
        if not txt or low in _SUB_JUNK or "blank_audio" in low:
            continue
        if _HALLUCINATION_RE.match(low):
            continue
        # Drop Whisper repetition-loop hallucinations on music/non-speech (e.g. "oh oh oh oh")
        if re.search(r"(\b\S+\b)(?:[\s,!.?]+\1){3,}", low):
            continue

        o = seg.get("offsets") or {}
        seg_st = offset + (o.get("from") or 0) / 1000.0
        seg_en = offset + (o.get("to") or 0) / 1000.0

        # Use word-token offsets & confidence from -ojf to prevent 5-15s early/stuck cues
        tokens = seg.get("tokens") or []
        word_toks = []
        probs = []
        for tk in tokens:
            t_str = str(tk.get("text") or "")
            if t_str.startswith("[_") or not t_str.strip():
                continue
            cleaned_tok = _NONSPEECH_TAG_RE.sub("", t_str).strip()
            if not cleaned_tok or not re.search(r"[\w]", cleaned_tok, re.UNICODE):
                continue
            word_toks.append(tk)
            if isinstance(tk.get("p"), (int, float)):
                probs.append(float(tk["p"]))

        if probs:
            avg_p = sum(probs) / len(probs)
            if avg_p < 0.24 and len(word_toks) <= 5:
                continue

        if word_toks:
            first_from = (word_toks[0].get("offsets") or {}).get("from")
            last_to = (word_toks[-1].get("offsets") or {}).get("to")
            if isinstance(first_from, (int, float)):
                seg_st = max(seg_st, offset + (first_from / 1000.0) - 0.06)
            if isinstance(last_to, (int, float)):
                seg_en = min(seg_en, offset + (last_to / 1000.0) + 0.20)

        words_count = max(1, len(txt.split()))
        max_reasonable_dur = max(2.2, words_count * 0.65 + 1.2)
        if seg_en <= seg_st:
            seg_en = seg_st + min(2.0, max_reasonable_dur)
        elif seg_en - seg_st > max_reasonable_dur:
            seg_en = seg_st + max_reasonable_dur

        seg_en = min(seg_en, window_end + 0.35)
        mid = 0.5 * (seg_st + seg_en)
        if min_keep_start > 0.05 and mid < (min_keep_start - 0.12):
            continue
        seg_st = max(seg_st, min_keep_start - 0.25) if min_keep_start > 0.05 else max(0.0, seg_st)
        if seg_en <= seg_st + 0.12:
            continue

        if cues and txt.lower() == (last_txt or "").lower() and seg_st - cues[-1]["end"] < 1.2:
            cues[-1]["end"] = round(min(seg_en, cues[-1]["start"] + max_reasonable_dur + 1.0), 3)
            continue

        last_txt = txt
        cues.append({"start": round(seg_st, 3), "end": round(seg_en, 3), "text": txt})
    return cues


def _subs_disk_cache_dir():
    d = os.path.join(DOWNLOADS_DIR, ".subs_cache")
    os.makedirs(d, exist_ok=True)
    return d


def _subs_sidecar_path(target_id, model):
    h = hashlib.sha1(f"{target_id}:{model}".encode("utf-8", "ignore")).hexdigest()[:20]
    return os.path.join(_subs_disk_cache_dir(), f"ai_{h}.json")


def _load_disk_ai_window(target_id, model, win_key):
    p = _subs_sidecar_path(target_id, model)
    if not os.path.isfile(p):
        return None
    try:
        with open(p, "r", encoding="utf-8") as f:
            d = json.load(f)
        return (d.get("windows") or {}).get(str(win_key))
    except Exception:
        return None


def _save_disk_ai_window(target_id, model, win_key, res):
    p = _subs_sidecar_path(target_id, model)
    try:
        d = {"target": target_id, "model": model, "windows": {}}
        if os.path.isfile(p):
            try:
                with open(p, "r", encoding="utf-8") as f:
                    old = json.load(f)
                if isinstance(old, dict) and isinstance(old.get("windows"), dict):
                    d["windows"] = old["windows"]
            except Exception:
                pass
        d["windows"][str(win_key)] = res
        tmp = p + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(d, f, ensure_ascii=False)
        os.replace(tmp, p)
    except Exception:
        pass


def _fmt_srt_ts(sec):
    ms_total = max(0, int(round(float(sec) * 1000)))
    hh, rem = divmod(ms_total, 3600000)
    mm, rem = divmod(rem, 60000)
    ss, ms = divmod(rem, 1000)
    return f"{hh:02d}:{mm:02d}:{ss:02d},{ms:03d}"


def export_subtitles_srt(vkey="", local_file="", model="base", source="auto"):
    """Export official Pornhub captions or accumulated disk-cached AI subtitles as a clean .srt file."""
    cues = []
    fname_stem = "subtitles"
    if source in ("ph", "auto") and vkey:
        try:
            ph = get_ph_subtitles(vkey)
            if ph.get("available") and ph.get("cues"):
                cues = ph["cues"]
                fname_stem = f"{vkey}_pornhub"
        except Exception:
            pass
    if not cues:
        target_id = f"file:{os.path.basename(local_file)}" if local_file else f"vkey:{vkey}"
        fname_stem = os.path.splitext(os.path.basename(local_file))[0] if local_file else (vkey or "subtitles")
        fname_stem = f"{fname_stem}_{model}"
        p = _subs_sidecar_path(target_id, model)
        if os.path.isfile(p):
            try:
                with open(p, "r", encoding="utf-8") as f:
                    d = json.load(f)
                for w in (d.get("windows") or {}).values():
                    cues.extend(w.get("cues") or [])
            except Exception:
                pass
    cues.sort(key=lambda c: float(c.get("start") or 0))
    dedup = []
    for c in cues:
        txt = str(c.get("text") or "").strip()
        if not txt:
            continue
        st = float(c.get("start") or 0)
        en = max(st + 0.4, float(c.get("end") or (st + 1.5)))
        if dedup and abs(st - dedup[-1]["start"]) < 0.15 and txt == dedup[-1]["text"]:
            continue
        dedup.append({"start": st, "end": en, "text": txt})
    if not dedup:
        raise ValueError("No subtitles generated or cached yet for this video")
    blocks = [
        f"{idx}\n{_fmt_srt_ts(c['start'])} --> {_fmt_srt_ts(c['end'])}\n{c['text']}"
        for idx, c in enumerate(dedup, start=1)
    ]
    safe_dl = re.sub(r"[^a-zA-Z0-9._ -]", "_", fname_stem).strip()[:80] or "subtitles"
    return "\n\n".join(blocks) + "\n", f"{safe_dl}.srt"


def _cache_ai_result(key, res, disk_target="", model="", win_key=""):
    with _CACHE_LOCK:
        if len(_AI_SUBS_CACHE) > 3000:
            _AI_SUBS_CACHE.clear()
        _AI_SUBS_CACHE[key] = res
    if disk_target:
        _save_disk_ai_window(disk_target, model, win_key, res)


def get_ai_subtitle_window(vkey="", local_file="", start=0.0, model="base", cancel_check=None):
    if not ai_tools_ready():
        raise RuntimeError("Local AI subtitle tools are only available on Desktop (run setup_ai.py)")
    model = model if model in WHISPER_MODES else "base"
    start = max(0.0, float(start))
    t0 = time.time()

    # ---------- Offline downloaded file ----------
    if local_file:
        safe = os.path.basename(local_file)
        fpath = os.path.join(DOWNLOADS_DIR, safe)
        if not os.path.isfile(fpath):
            raise RuntimeError("Local file not found")
        win_start = math.floor(start / AI_LOCAL_WINDOW) * AI_LOCAL_WINDOW
        key = f"file_v2:{safe}:{model}:{win_start}"
        disk_target = f"file:{safe}"
        with _CACHE_LOCK:
            if key in _AI_SUBS_CACHE:
                return _AI_SUBS_CACHE[key]
        disk_hit = _load_disk_ai_window(disk_target, model, win_start)
        if disk_hit:
            _cache_ai_result(key, disk_hit)
            return disk_hit
        with _WHISPER_LOCK:
            with _CACHE_LOCK:
                if key in _AI_SUBS_CACHE:
                    return _AI_SUBS_CACHE[key]
            if cancel_check and cancel_check():
                raise ConnectionAbortedError("Subtitle request cancelled by client")
            overlap = 1.5 if win_start >= 1.5 else 0.0
            dec_start = win_start - overlap
            dec_dur = AI_LOCAL_WINDOW + overlap
            prev_p = _AI_LAST_PROMPT.get((disk_target, model), "") if win_start > 0 else ""
            with tempfile.TemporaryDirectory() as td:
                wav = os.path.join(td, "a.wav")
                actual = _decode_to_wav(
                    ["-ss", f"{dec_start:.3f}", "-t", f"{dec_dur:.3f}", "-i", fpath],
                    wav,
                    cancel_check=cancel_check,
                )
                trans = (
                    _run_whisper(wav, model, os.path.join(td, "out"), prev_prompt=prev_p, cancel_check=cancel_check)
                    if actual > 0.3
                    else []
                )
            eff_len = max(0.1, actual - overlap)
            win_end = win_start + eff_len
            cues = _clean_whisper_cues(trans, dec_start, win_end, min_keep_start=win_start)
            if cues:
                _AI_LAST_PROMPT[(disk_target, model)] = cues[-1]["text"]
            res = {
                "window_start": win_start,
                "window_end": round(win_end, 3),
                "is_last": eff_len < AI_LOCAL_WINDOW - 0.5,
                "model": model,
                "cues": cues,
                "elapsed": round(time.time() - t0, 2),
            }
            _cache_ai_result(key, res, disk_target=disk_target, model=model, win_key=win_start)
            return res

    # ---------- Online video via HLS segments (with MP4 range fallback!) ----------
    vkey = (vkey or "").strip()
    if not vkey:
        raise ValueError("Missing vkey or file")
    disk_target = f"vkey:{vkey}"

    for attempt in range(2):
        plan = None
        try:
            plan = get_hls_audio_plan(vkey, force=(attempt == 1))
        except Exception:
            plan = None

        if not plan:
            # Fallback to direct MP4 stream via FFmpeg HTTP range seeking when HLS is unavailable
            w = get_video_watch_details(vkey, force_refresh=(attempt == 1))
            raw_mp4s = w["streams"].get("_raw_mp4_map") or {}
            if not raw_mp4s:
                raise RuntimeError("No HLS or MP4 stream available for audio extraction")
            lowest_q = min(raw_mp4s.keys())
            mp4_url = raw_mp4s[lowest_q]
            win_start = math.floor(start / AI_LOCAL_WINDOW) * AI_LOCAL_WINDOW
            key = f"mp4_v2:{vkey}:{model}:{win_start}"
            with _CACHE_LOCK:
                if key in _AI_SUBS_CACHE:
                    return _AI_SUBS_CACHE[key]
            disk_hit = _load_disk_ai_window(disk_target, model, f"mp4_{win_start}")
            if disk_hit:
                _cache_ai_result(key, disk_hit)
                return disk_hit
            with _WHISPER_LOCK:
                if cancel_check and cancel_check():
                    raise ConnectionAbortedError("Subtitle request cancelled by client")
                overlap = 1.5 if win_start >= 1.5 else 0.0
                dec_start = win_start - overlap
                dec_dur = AI_LOCAL_WINDOW + overlap
                prev_p = _AI_LAST_PROMPT.get((disk_target, model), "") if win_start > 0 else ""
                with tempfile.TemporaryDirectory() as td:
                    wav = os.path.join(td, "a.wav")
                    actual = _decode_to_wav(
                        [
                            "-headers", f"Referer: https://www.pornhub.com/\r\nUser-Agent: {USER_AGENT}\r\n",
                            "-ss", f"{dec_start:.3f}",
                            "-t", f"{dec_dur:.3f}",
                            "-i", mp4_url,
                        ],
                        wav,
                        cancel_check=cancel_check,
                    )
                    trans = (
                        _run_whisper(wav, model, os.path.join(td, "out"), prev_prompt=prev_p, cancel_check=cancel_check)
                        if actual > 0.3
                        else []
                    )
                eff_len = max(0.1, actual - overlap)
                win_end = win_start + eff_len
                cues = _clean_whisper_cues(trans, dec_start, win_end, min_keep_start=win_start)
                if cues:
                    _AI_LAST_PROMPT[(disk_target, model)] = cues[-1]["text"]
                res = {
                    "window_start": win_start,
                    "window_end": round(win_end, 3),
                    "is_last": eff_len < AI_LOCAL_WINDOW - 0.5,
                    "model": model,
                    "cues": cues,
                    "elapsed": round(time.time() - t0, 2),
                }
                _cache_ai_result(key, res, disk_target=disk_target, model=model, win_key=f"mp4_{win_start}")
                return res

        segs = plan["segments"]
        idx = len(segs) - 1
        for i, s in enumerate(segs):
            if s["end"] > start + 0.01:
                idx = i
                break
        j, acc = idx, 0.0
        while j < len(segs):
            acc += segs[j]["end"] - segs[j]["start"]
            if acc >= AI_HLS_MIN_WINDOW:
                break
            j += 1
        j = min(j, len(segs) - 1)
        win_start, win_end = segs[idx]["start"], segs[j]["end"]
        key = f"hls_v2:{vkey}:{model}:{idx}"
        with _CACHE_LOCK:
            if key in _AI_SUBS_CACHE:
                return _AI_SUBS_CACHE[key]
        disk_hit = _load_disk_ai_window(disk_target, model, f"hls_{idx}")
        if disk_hit:
            _cache_ai_result(key, disk_hit)
            return disk_hit

        # Prepend 1 short preceding segment when available so cross-segment words aren't clipped
        lead_idx = idx - 1 if (idx > 0 and (segs[idx - 1]["end"] - segs[idx - 1]["start"]) <= 6.5) else idx
        dec_start = segs[lead_idx]["start"]

        try:
            urls = ([plan["init"]] if plan["init"] else []) + [s["url"] for s in segs[lead_idx : j + 1]]
            with ThreadPoolExecutor(max_workers=4) as pool:
                blobs = list(pool.map(_fetch_media_bytes, urls))
        except Exception:
            if attempt == 0:
                continue  # signed URLs may have expired -> refresh plan once
            raise

        with _WHISPER_LOCK:
            with _CACHE_LOCK:
                if key in _AI_SUBS_CACHE:
                    return _AI_SUBS_CACHE[key]
            if cancel_check and cancel_check():
                raise ConnectionAbortedError("Subtitle request cancelled by client")
            prev_p = _AI_LAST_PROMPT.get((disk_target, model), "") if idx > 0 else ""
            with tempfile.TemporaryDirectory() as td:
                media = os.path.join(td, "slice.mp4")
                with open(media, "wb") as f:
                    for b in blobs:
                        f.write(b)
                wav = os.path.join(td, "a.wav")
                actual = _decode_to_wav(["-i", media], wav, cancel_check=cancel_check)
                trans = (
                    _run_whisper(wav, model, os.path.join(td, "out"), prev_prompt=prev_p, cancel_check=cancel_check)
                    if actual > 0.3
                    else []
                )
            cues = _clean_whisper_cues(
                trans,
                dec_start,
                win_end,
                min_keep_start=win_start if lead_idx < idx else 0.0,
            )
            if cues:
                _AI_LAST_PROMPT[(disk_target, model)] = cues[-1]["text"]
            res = {
                "window_start": round(win_start, 3),
                "window_end": round(win_end, 3),
                "is_last": j >= len(segs) - 1,
                "model": model,
                "cues": cues,
                "elapsed": round(time.time() - t0, 2),
            }
            _cache_ai_result(key, res, disk_target=disk_target, model=model, win_key=f"hls_{idx}")
            return res

    raise RuntimeError("Could not transcribe this window")


def perform_desktop_self_update():
    """1-Click Desktop In-App Self-Updater: downloads PH-Explorer-Desktop.zip from GitHub Releases and updates core files safely."""
    if IS_ANDROID:
        raise RuntimeError("Use the Android APK in-app updater on mobile")
    rel = check_github_latest_release(force=True)
    tag = rel.get("latest_tag") or ""
    zip_url = f"https://github.com/{GITHUB_REPO}/releases/download/{urllib.parse.quote(tag)}/PH-Explorer-Desktop.zip" if tag else f"https://github.com/{GITHUB_REPO}/releases/latest/download/PH-Explorer-Desktop.zip"
    req = urllib.request.Request(zip_url, headers={"User-Agent": f"PH-Explorer/{APP_VERSION}"})
    px_op = _get_system_proxy_opener()
    with tempfile.TemporaryDirectory() as td:
        zpath = os.path.join(td, "update.zip")
        if px_op is not None:
            with px_op.open(req, timeout=45) as resp, open(zpath, "wb") as out_f:
                shutil.copyfileobj(resp, out_f)
        else:
            with urllib.request.urlopen(req, timeout=45, context=_SSL_CTX) as resp, open(zpath, "wb") as out_f:
                shutil.copyfileobj(resp, out_f)
        updatable = {"index.html", "server.py", "setup_ai.py", "start_server.bat", "start.sh"}
        updated_files = []
        with zipfile.ZipFile(zpath, "r") as zf:
            for member in zf.namelist():
                base = os.path.basename(member)
                if base in updatable:
                    dest = os.path.join(BASE_DIR, base)
                    tmp_dest = dest + ".upd.tmp"
                    with zf.open(member) as src, open(tmp_dest, "wb") as dst:
                        shutil.copyfileobj(src, dst)
                    if os.path.getsize(tmp_dest) > 0:
                        os.replace(tmp_dest, dest)
                        updated_files.append(base)
        _INDEX_HTML_CACHE.clear()
        return {
            "ok": True,
            "updated_to": tag or rel.get("latest_version") or "latest",
            "updated_files": updated_files,
            "restart_recommended": "server.py" in updated_files,
        }


def rewrite_m3u8_manifest(manifest_text, base_url, api_prefix):
    def wrap(u):
        resolved = urllib.parse.urljoin(base_url, u.strip())
        return f"{api_prefix}/api/hls?url={urllib.parse.quote(resolved, safe='')}"

    out_lines = []
    for line in manifest_text.splitlines():
        stripped = line.strip()
        if not stripped:
            out_lines.append("")
            continue
        if stripped.startswith("#"):
            rewritten_tag = re.sub(
                r'URI="([^"]+)"',
                lambda m: f'URI="{wrap(m.group(1))}"',
                stripped,
            )
            out_lines.append(rewritten_tag)
        else:
            out_lines.append(wrap(stripped))
    return "\n".join(out_lines) + "\n"


_M3U8_CACHE = {}  # url -> (ts, raw_text)
_INDEX_HTML_CACHE = {"mtime": 0.0, "raw": b"", "gz": b"", "etag": ""}


def _fetch_m3u8_cached(url, ttl=45.0):
    now = time.time()
    with _CACHE_LOCK:
        ent = _M3U8_CACHE.get(url)
        if ent and now - ent[0] < ttl:
            return ent[1]
    raw_bytes, _ = ka_fetch_bytes(
        url,
        headers={"Referer": "https://www.pornhub.com/", "Accept-Encoding": "gzip, deflate"},
        timeout=12,
        retries=2,
    )
    txt = raw_bytes.decode("utf-8", "ignore")
    with _CACHE_LOCK:
        if len(_M3U8_CACHE) > 250:
            _M3U8_CACHE.clear()
        _M3U8_CACHE[url] = (now, txt)
    return txt


def _prewarm_hls_manifest(master_url):
    try:
        mt = _fetch_m3u8_cached(master_url)
        if "#EXTINF" not in mt:
            rel = [l.strip() for l in mt.splitlines() if l.strip() and not l.startswith("#")]
            if rel:
                child = urllib.parse.urljoin(master_url, rel[0])
                _fetch_m3u8_cached(child)
    except Exception:
        pass


_ALLOWED_ORIGINS_RE = re.compile(r"^(?:null|https?://(?:127\.0\.0\.1|localhost)(?::\d+)?)$", re.I)


class AppHandler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def end_headers(self):
        origin = (self.headers.get("Origin") or "").strip()
        if origin and _ALLOWED_ORIGINS_RE.match(origin):
            self.send_header("Access-Control-Allow-Origin", origin)
            self.send_header("Vary", "Origin")
        else:
            self.send_header("Access-Control-Allow-Origin", f"http://127.0.0.1:{PORT}")
        self.send_header("Access-Control-Allow-Methods", "GET, POST, HEAD, OPTIONS")
        self.send_header("Access-Control-Allow-Headers", "Content-Type, Range, X-Filename")
        self.send_header(
            "Access-Control-Expose-Headers",
            "Content-Length, Content-Range, Accept-Ranges",
        )
        super().end_headers()

    def do_OPTIONS(self):
        try:
            self.send_response(204)
            self.send_header("Content-Length", "0")
            self.end_headers()
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
            return

    def do_HEAD(self):
        return self.do_GET()

    def send_json(self, payload, status=200):
        try:
            body = json.dumps(payload, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
            accept_gz = "gzip" in (self.headers.get("Accept-Encoding") or "").lower()
            use_gz = accept_gz and len(body) > 1400
            if use_gz:
                body = gzip.compress(body, compresslevel=4)
            self.send_response(status)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            if use_gz:
                self.send_header("Content-Encoding", "gzip")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            if self.command != "HEAD":
                self.wfile.write(body)
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
            return

    def read_json_body(self):
        clen = _safe_int(self.headers.get("Content-Length"), 0, 0)
        if clen <= 0:
            return {}
        raw = self.rfile.read(clen).decode("utf-8", "ignore")
        return json.loads(raw) if raw else {}

    def handle_local_video_stream(self, filename):
        safe = os.path.basename(filename or "")
        fpath = os.path.join(DOWNLOADS_DIR, safe)
        if not safe or not os.path.isfile(fpath):
            return self.send_json({"error": "Local file not found"}, status=404)

        total = os.path.getsize(fpath)
        if total <= 0:
            return self.send_json({"error": "Local video file is empty (0 bytes)"}, status=416)

        range_hdr = self.headers.get("Range")
        start_b, end_b = 0, total - 1
        status = 200

        if range_hdr and range_hdr.startswith("bytes="):
            m = re.match(r"bytes=(\d*)-(\d*)", range_hdr)
            if m:
                s_str, e_str = m.groups()
                if not s_str and e_str:
                    # RFC 9110 suffix byte-range: bytes=-N -> last N bytes
                    suffix_len = max(1, int(e_str))
                    start_b = max(0, total - suffix_len)
                    end_b = total - 1
                    status = 206
                elif s_str:
                    start_b = int(s_str)
                    end_b = min(total - 1, int(e_str)) if e_str else (total - 1)
                    if start_b >= total or start_b > end_b:
                        try:
                            self.send_response(416)
                            self.send_header("Content-Range", f"bytes */{total}")
                            self.send_header("Content-Length", "0")
                            self.end_headers()
                        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
                            pass
                        return
                    status = 206

        length = (end_b - start_b) + 1
        try:
            self.send_response(status)
            self.send_header("Content-Type", "video/mp4")
            self.send_header("Accept-Ranges", "bytes")
            self.send_header("Content-Length", str(length))
            if status == 206:
                self.send_header("Content-Range", f"bytes {start_b}-{end_b}/{total}")
            self.end_headers()
            if self.command == "HEAD":
                return

            with open(fpath, "rb") as f:
                f.seek(start_b)
                remaining = length
                while remaining > 0:
                    chunk = f.read(min(65536, remaining))
                    if not chunk:
                        break
                    self.wfile.write(chunk)
                    remaining -= len(chunk)
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
            return

    def handle_hls_proxy(self, target):
        if not is_allowed_media_host(target):
            return self.send_json({"error": "Disallowed media host"}, status=400)

        path_lower = urllib.parse.urlsplit(target).path.lower()
        want_m3u8 = path_lower.endswith(".m3u8")
        try:
            if want_m3u8:
                raw_txt = _fetch_m3u8_cached(target)
                host_hdr = self.headers.get("Host") or f"127.0.0.1:{PORT}"
                api_prefix = f"http://{host_hdr}"
                rewritten = rewrite_m3u8_manifest(raw_txt, target, api_prefix).encode("utf-8")
                accept_gz = "gzip" in (self.headers.get("Accept-Encoding") or "").lower()
                if accept_gz and len(rewritten) > 1024:
                    rewritten = gzip.compress(rewritten, compresslevel=4)
                    self.send_response(200)
                    self.send_header("Content-Encoding", "gzip")
                else:
                    self.send_response(200)
                self.send_header("Content-Type", "application/vnd.apple.mpegurl")
                self.send_header("Cache-Control", "no-cache")
                self.send_header("Content-Length", str(len(rewritten)))
                self.end_headers()
                self.wfile.write(rewritten)
                return

            # If an OS HTTP/HTTPS proxy is active, stream through it so phncdn.com sees the same IP as pornhub.com
            px_op = _get_system_proxy_opener()
            if px_op is not None:
                px_req = urllib.request.Request(
                    target,
                    headers={
                        "User-Agent": USER_AGENT,
                        "Referer": "https://www.pornhub.com/",
                        "Accept-Encoding": "identity",
                    },
                )
                with px_op.open(px_req, timeout=16) as resp:
                    ctype = (resp.headers.get("Content-Type") or "video/mp2t").lower()
                    clen = resp.headers.get("Content-Length")
                    self.send_response(200)
                    self.send_header("Content-Type", ctype)
                    self.send_header("Cache-Control", "public, max-age=600")
                    if clen:
                        self.send_header("Content-Length", clen)
                    else:
                        self.send_header("Connection", "close")
                        self.close_connection = True
                    self.end_headers()
                    while True:
                        chunk = resp.read(65536)
                        if not chunk:
                            break
                        self.wfile.write(chunk)
                return

            # Stream HLS .ts / .m4s media segments in 64 KB chunks directly off warm Keep-Alive sockets
            cur_url = target
            for _hop in range(4):
                sp = urllib.parse.urlsplit(cur_url)
                scheme = (sp.scheme or "https").lower()
                host = sp.hostname or ""
                port = sp.port or (443 if scheme == "https" else 80)
                path_q = (sp.path or "/") + (f"?{sp.query}" if sp.query else "")

                last_exc = None
                redirect_to = None
                for attempt in range(3):
                    conn, was_reused = _ka_checkout(scheme, host, port, 14)
                    try:
                        conn.request(
                            "GET",
                            path_q,
                            headers={
                                "User-Agent": USER_AGENT,
                                "Referer": "https://www.pornhub.com/",
                                "Accept-Encoding": "identity",
                                "Connection": "keep-alive",
                            },
                        )
                        resp = conn.getresponse()
                        status = resp.status
                        rhdrs = {k.lower(): v for k, v in resp.getheaders()}
                        if status in (301, 302, 303, 307, 308) and rhdrs.get("location"):
                            resp.read()
                            if "close" not in rhdrs.get("connection", "").lower() and not resp.will_close:
                                _ka_checkin(scheme, host, port, conn)
                            else:
                                conn.close()
                            redirect_to = urllib.parse.urljoin(cur_url, rhdrs["location"])
                            last_exc = None
                            break
                        if status >= 400:
                            resp.read()
                            conn.close()
                            return self.send_json({"error": f"Upstream HTTP {status}"}, status=status)

                        ctype = (rhdrs.get("content-type") or "video/mp2t").lower()
                        clen = rhdrs.get("content-length")
                        self.send_response(200)
                        self.send_header("Content-Type", ctype)
                        self.send_header("Cache-Control", "public, max-age=600")
                        if clen:
                            self.send_header("Content-Length", clen)
                        else:
                            self.send_header("Connection", "close")
                            self.close_connection = True
                        self.end_headers()

                        stream_completed = False
                        try:
                            while True:
                                chunk = resp.read(65536)
                                if not chunk:
                                    stream_completed = True
                                    break
                                self.wfile.write(chunk)
                        finally:
                            if stream_completed and "close" not in rhdrs.get("connection", "").lower() and not resp.will_close:
                                _ka_checkin(scheme, host, port, conn)
                            else:
                                try:
                                    conn.close()
                                except Exception:
                                    pass
                        return
                    except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
                        try:
                            conn.close()
                        except Exception:
                            pass
                        return
                    except Exception as exc:
                        last_exc = exc
                        try:
                            conn.close()
                        except Exception:
                            pass
                        if not was_reused and attempt >= 2:
                            break
                        if not was_reused:
                            time.sleep(0.2 * (attempt + 1))

                if redirect_to:
                    cur_url = redirect_to
                    continue
                if last_exc is not None:
                    raise last_exc
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
            return
        except urllib.error.HTTPError as exc:
            return self.send_json({"error": f"Upstream HTTP {exc.code}"}, status=exc.code)
        except Exception as exc:
            return self.send_json({"error": str(exc)}, status=502)

    def handle_mp4_stream(self, target, download_name=""):
        if not is_allowed_media_host(target):
            return self.send_json({"error": "Disallowed media host"}, status=400)

        path_low = urllib.parse.urlsplit(target).path.lower()
        default_mime = "video/webm" if path_low.endswith(".webm") else "video/mp4"
        range_hdr = self.headers.get("Range")

        px_op = _get_system_proxy_opener()
        if px_op is not None:
            headers = {
                "User-Agent": USER_AGENT,
                "Referer": "https://www.pornhub.com/",
                "Accept-Encoding": "identity",
            }
            if range_hdr:
                headers["Range"] = range_hdr
            req = urllib.request.Request(target, headers=headers)
            try:
                with px_op.open(req, timeout=16) as resp:
                    status = resp.status
                    ctype = resp.headers.get("Content-Type") or default_mime
                    if path_low.endswith(".webm") and "mp4" in ctype.lower():
                        ctype = "video/webm"
                    self.send_response(status)
                    self.send_header("Content-Type", ctype)
                    self.send_header("Accept-Ranges", "bytes")
                    clen = resp.headers.get("Content-Length")
                    if clen:
                        self.send_header("Content-Length", clen)
                    else:
                        self.send_header("Connection", "close")
                        self.close_connection = True
                    crange = resp.headers.get("Content-Range")
                    if crange:
                        self.send_header("Content-Range", crange)
                    if download_name:
                        safe_name = re.sub(r'[^a-zA-Z0-9._ ()-]', "_", download_name)[:95]
                        self.send_header("Content-Disposition", f'attachment; filename="{safe_name}.mp4"')
                    self.end_headers()
                    if self.command == "HEAD":
                        return
                    while True:
                        chunk = resp.read(65536)
                        if not chunk:
                            break
                        self.wfile.write(chunk)
                return
            except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
                return
            except urllib.error.HTTPError as exc:
                return self.send_json({"error": f"Upstream HTTP {exc.code}"}, status=exc.code)
            except Exception as exc:
                record_server_error("/api/stream", exc, 502)
                return self.send_json({"error": str(exc)}, status=502)

        # Direct Keep-Alive pooled streaming (instant card hover previews & rapid MP4 Range seeks!)
        cur_url = target
        try:
            for _hop in range(4):
                sp = urllib.parse.urlsplit(cur_url)
                scheme = (sp.scheme or "https").lower()
                host = sp.hostname or ""
                port = sp.port or (443 if scheme == "https" else 80)
                path_q = (sp.path or "/") + (f"?{sp.query}" if sp.query else "")

                req_hdrs = {
                    "User-Agent": USER_AGENT,
                    "Referer": "https://www.pornhub.com/",
                    "Accept-Encoding": "identity",
                    "Connection": "keep-alive",
                }
                if range_hdr:
                    req_hdrs["Range"] = range_hdr

                last_exc = None
                redirect_to = None
                for attempt in range(3):
                    conn, was_reused = _ka_checkout(scheme, host, port, 16)
                    try:
                        conn.request("GET", path_q, headers=req_hdrs)
                        resp = conn.getresponse()
                        status = resp.status
                        rhdrs = {k.lower(): v for k, v in resp.getheaders()}
                        if status in (301, 302, 303, 307, 308) and rhdrs.get("location"):
                            resp.read()
                            if "close" not in rhdrs.get("connection", "").lower() and not resp.will_close:
                                _ka_checkin(scheme, host, port, conn)
                            else:
                                conn.close()
                            redirect_to = urllib.parse.urljoin(cur_url, rhdrs["location"])
                            last_exc = None
                            break
                        if status >= 400:
                            resp.read()
                            conn.close()
                            return self.send_json({"error": f"Upstream HTTP {status}"}, status=status)

                        ctype = rhdrs.get("content-type") or default_mime
                        if path_low.endswith(".webm") and "mp4" in ctype.lower():
                            ctype = "video/webm"
                        clen = rhdrs.get("content-length")
                        crange = rhdrs.get("content-range")

                        self.send_response(status)
                        self.send_header("Content-Type", ctype)
                        self.send_header("Accept-Ranges", "bytes")
                        if clen:
                            self.send_header("Content-Length", clen)
                        else:
                            self.send_header("Connection", "close")
                            self.close_connection = True
                        if crange:
                            self.send_header("Content-Range", crange)
                        if download_name:
                            safe_name = re.sub(r'[^a-zA-Z0-9._ ()-]', "_", download_name)[:95]
                            self.send_header("Content-Disposition", f'attachment; filename="{safe_name}.mp4"')
                        self.end_headers()

                        if self.command == "HEAD":
                            conn.close()
                            return

                        stream_completed = False
                        try:
                            while True:
                                chunk = resp.read(65536)
                                if not chunk:
                                    stream_completed = True
                                    break
                                self.wfile.write(chunk)
                        finally:
                            if stream_completed and "close" not in rhdrs.get("connection", "").lower() and not resp.will_close:
                                _ka_checkin(scheme, host, port, conn)
                            else:
                                try:
                                    conn.close()
                                except Exception:
                                    pass
                        return
                    except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
                        try:
                            conn.close()
                        except Exception:
                            pass
                        return
                    except Exception as exc:
                        last_exc = exc
                        try:
                            conn.close()
                        except Exception:
                            pass
                        if not was_reused and attempt >= 2:
                            break
                        if not was_reused:
                            time.sleep(0.2 * (attempt + 1))

                if redirect_to:
                    cur_url = redirect_to
                    continue
                if last_exc is not None:
                    raise last_exc
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
            return
        except urllib.error.HTTPError as exc:
            return self.send_json({"error": f"Upstream HTTP {exc.code}"}, status=exc.code)
        except Exception as exc:
            record_server_error("/api/stream", exc, 502)
            return self.send_json({"error": str(exc)}, status=502)

    def handle_library_upload_temp(self, qs):
        try:
            _cleanup_old_staging_files()
            clen = int(self.headers.get("Content-Length") or "0")
            if clen <= 0:
                return self.send_json({"error": "Empty file upload"}, status=400)
            raw_name = urllib.parse.unquote(
                (qs.get("name") or [self.headers.get("X-Filename") or "video.mp4"])[0]
            )
            orig_base = os.path.basename(raw_name) or "video.mp4"
            safe_orig = re.sub(r'[<>:"/\\|?*\x00-\x1f]', "_", orig_base).strip(" .") or "video.mp4"
            staged_name = f"{uuid.uuid4().hex[:8]}_{safe_orig}"
            staged_path = os.path.join(_staging_dir(), staged_name)

            remaining = clen
            with open(staged_path, "wb") as out_f:
                while remaining > 0:
                    chunk = self.rfile.read(min(65536, remaining))
                    if not chunk:
                        break
                    out_f.write(chunk)
                    remaining -= len(chunk)

            probe = _probe_video_file(staged_path)
            probe["filename"] = orig_base
            probe["suggested_title"] = _clean_title_from_filename(orig_base)
            vk_m = _VIEWKEY_FILENAME_RE.search(orig_base)
            if vk_m:
                probe["guessed_viewkey"] = vk_m.group(1)

            return self.send_json({
                "ok": True,
                "cancelled": False,
                "path": staged_path,
                "is_staged": True,
                "already_in_downloads": False,
                "probe": probe,
            })
        except Exception as exc:
            return self.send_json({"error": str(exc)}, status=500)

    def do_POST(self):
        parsed = urllib.parse.urlsplit(self.path)
        path = parsed.path
        if path == "/api/library/upload_temp":
            return self.handle_library_upload_temp(urllib.parse.parse_qs(parsed.query))

        try:
            payload = self.read_json_body()
        except Exception as exc:
            return self.send_json({"error": f"Invalid JSON: {exc}"}, status=400)

        if path == "/api/downloads/start":
            try:
                job = start_turbo_download(payload)
                return self.send_json({"ok": True, "job": job})
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=500)

        if path == "/api/downloads/cancel":
            jid = str(payload.get("job_id") or "")
            return self.send_json(cancel_turbo_download(jid))

        if path == "/api/downloads/delete":
            fname = str(payload.get("filename") or "")
            try:
                return self.send_json(delete_downloaded_file(fname))
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/downloads/progress":
            try:
                return self.send_json(
                    update_offline_video_progress(
                        payload.get("filename") or "",
                        payload.get("progress_sec") or 0,
                        payload.get("duration_seconds") or 0,
                    )
                )
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/collections/create":
            try:
                return self.send_json(create_collection(payload.get("name") or ""))
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/collections/delete":
            try:
                return self.send_json(delete_collection(payload.get("id") or ""))
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/collections/toggle":
            try:
                return self.send_json(
                    toggle_collection_item(
                        payload.get("collection_id") or "favorites",
                        payload.get("video") or payload.get("item") or {},
                    )
                )
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/net_config":
            try:
                cfg = set_net_config(payload)
                return self.send_json({
                    "ok": True,
                    "doh_enabled": bool(cfg.get("doh_enabled")),
                    "swr_enabled": bool(cfg.get("swr_feed_cache", True)),
                    "config": cfg,
                })
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/self_update":
            try:
                return self.send_json(perform_desktop_self_update())
            except Exception as exc:
                record_server_error(path, exc, 500)
                return self.send_json({"error": str(exc)}, status=500)

        if path == "/api/library/pick_file":
            try:
                return self.send_json(pick_local_video_dialog())
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=500)

        if path == "/api/library/pick_folder":
            try:
                return self.send_json(pick_local_folder_dialog())
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=500)

        if path == "/api/library/scan_folder":
            try:
                return self.send_json(scan_local_video_folder(payload.get("folder") or ""))
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/library/batch_import":
            try:
                return self.send_json(batch_import_folder_videos(payload))
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/library/cleanup_staging":
            return self.send_json(_cleanup_old_staging_files(force_all=True))

        if path == "/api/library/probe_path":
            raw_p = str(payload.get("path") or "").strip().strip('"')
            try:
                abs_p = os.path.abspath(raw_p)
                probe = _probe_video_file(abs_p)
                in_dl = (
                    os.path.normcase(os.path.abspath(os.path.dirname(abs_p)))
                    == os.path.normcase(os.path.abspath(DOWNLOADS_DIR))
                )
                return self.send_json({
                    "ok": True,
                    "path": abs_p,
                    "already_in_downloads": in_dl,
                    "probe": probe,
                })
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/library/import":
            try:
                return self.send_json(import_or_update_library_video(payload))
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/library/repair":
            try:
                return self.send_json(repair_offline_library(payload))
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=500)

        if path == "/api/support/toggle":
            try:
                return self.send_json(set_support_enabled(bool(payload.get("enabled"))))
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/support/rotate":
            try:
                return self.send_json(rotate_support_uid())
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/support/send":
            try:
                return self.send_json(send_support_user_message(payload.get("body") or ""))
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/support/admin/send":
            try:
                return self.send_json(
                    admin_send_support_message(payload.get("to_uid") or "", payload.get("body") or "")
                )
            except PermissionError as exc:
                return self.send_json({"error": str(exc)}, status=403)
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/support/admin/thread_meta":
            try:
                return self.send_json(admin_update_thread_meta(payload))
            except PermissionError as exc:
                return self.send_json({"error": str(exc)}, status=403)
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/support/admin/set_agent":
            try:
                return self.send_json(admin_set_support_agent(payload))
            except PermissionError as exc:
                return self.send_json({"error": str(exc)}, status=403)
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/support/admin/broadcast":
            try:
                return self.send_json(admin_set_broadcast(payload))
            except PermissionError as exc:
                return self.send_json({"error": str(exc)}, status=403)
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/support/admin/delete_thread":
            try:
                return self.send_json(admin_delete_support_thread(payload.get("uid") or ""))
            except PermissionError as exc:
                return self.send_json({"error": str(exc)}, status=403)
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/shutdown":
            client_ip = (self.client_address[0] if self.client_address else "")
            if client_ip in ("127.0.0.1", "::1"):
                self.send_json({"ok": True, "shutting_down": True})
                threading.Thread(target=self.server.shutdown, daemon=True).start()
                return
            return self.send_json({"error": "Forbidden"}, status=403)

        return self.send_json({"error": "Not found"}, status=404)

    def do_GET(self):
        parsed = urllib.parse.urlsplit(self.path)
        path = parsed.path
        qs = urllib.parse.parse_qs(parsed.query)

        if path == "/api/health":
            ncfg = get_net_config()
            return self.send_json({
                "ok": True,
                "port": PORT,
                "version": APP_VERSION,
                "is_android": IS_ANDROID,
                "ai_available": ai_tools_ready(),
                "ai_modes": available_ai_modes(),
                "doh_enabled": bool(ncfg.get("doh_enabled")),
                "swr_enabled": bool(ncfg.get("swr_feed_cache", True)),
                "net_config": ncfg,
            })

        if path == "/api/net_config":
            ncfg = get_net_config()
            return self.send_json({
                "ok": True,
                "doh_enabled": bool(ncfg.get("doh_enabled")),
                "swr_enabled": bool(ncfg.get("swr_feed_cache", True)),
                "config": ncfg,
            })

        if path == "/api/diagnostics":
            return self.send_json({
                "ok": True,
                "version": APP_VERSION,
                "platform": _platform_label(),
                "is_android": IS_ANDROID,
                "system_proxy_active": bool(_get_system_proxy_opener() is not None),
                "net_config": get_net_config(),
                "ai_available": ai_tools_ready(),
                "ai_modes": available_ai_modes(),
                "recent_errors": get_recent_server_errors(),
            })

        if path == "/api/collections":
            return self.send_json(list_collections())

        if path == "/api/hd_thumbs":
            raw_ids = (qs.get("ids", [""])[0] or "").split(",")
            try:
                return self.send_json(resolve_hd_thumbnails(raw_ids))
            except Exception as exc:
                return self.send_json({"ok": False, "thumbs": {}, "error": str(exc)})

        if path == "/api/update_check":
            force = qs.get("force", ["0"])[0] == "1"
            return self.send_json(check_github_latest_release(force=force))

        if path == "/api/hottest":
            page = _safe_int(qs.get("page", ["1"])[0], 1, 1)
            cc = qs.get("cc", [""])[0]
            allow_swr = qs.get("swr", ["0"])[0] == "1"
            force_live = qs.get("live", ["0"])[0] == "1"
            try:
                return self.send_json(get_hottest_videos(page=page, cc=cc, allow_swr=allow_swr, force_live=force_live))
            except Exception as exc:
                record_server_error(path, exc, 502)
                return self.send_json({"error": str(exc)}, status=502)

        if path == "/api/search":
            q = qs.get("q", [""])[0]
            ordering = qs.get("ordering", ["relevant"])[0]
            period = qs.get("period", ["alltime"])[0]
            page = _safe_int(qs.get("page", ["1"])[0], 1, 1)
            try:
                return self.send_json(
                    search_videos(query=q, ordering=ordering, period=period, page=page)
                )
            except Exception as exc:
                record_server_error(path, exc, 502)
                return self.send_json({"error": str(exc)}, status=502)

        if path == "/api/autocomplete":
            q = qs.get("q", [""])[0]
            try:
                return self.send_json(get_search_autocomplete(q))
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=502)

        if path == "/api/performer":
            p_path = qs.get("path", [""])[0]
            p_name = qs.get("name", [""])[0]
            sort = qs.get("sort", ["newest"])[0]
            page = _safe_int(qs.get("page", ["1"])[0], 1, 1)
            try:
                return self.send_json(
                    get_performer_profile(path=p_path, name=p_name, sort=sort, page=page)
                )
            except Exception as exc:
                record_server_error(path, exc, 502)
                return self.send_json({"error": str(exc)}, status=502)

        if path == "/api/video":
            vid = qs.get("id", [""])[0]
            force_ref = qs.get("refresh", ["0"])[0] == "1"
            try:
                res = get_video_watch_details(vid, force_refresh=force_ref)
                # Strip internal _raw_mp4_map before sending to client
                public_res = {k: v for k, v in res.items() if not k.startswith("_")}
                public_streams = {
                    k: v for k, v in res["streams"].items() if not k.startswith("_")
                }
                public_res["streams"] = public_streams
                return self.send_json(public_res)
            except Exception as exc:
                record_server_error(path, exc, 502)
                return self.send_json({"error": str(exc)}, status=502)

        if path == "/api/support/status":
            return self.send_json(get_support_status())

        if path == "/api/support/broadcast_image":
            ts_k = qs.get("t", [""])[0]
            try:
                img_bytes, ctype = get_support_broadcast_image(ts_k)
                self.send_response(200)
                self.send_header("Content-Type", ctype)
                self.send_header("Cache-Control", "public, max-age=86400" if ts_k else "no-cache")
                self.send_header("Content-Length", str(len(img_bytes)))
                self.end_headers()
                if self.command != "HEAD":
                    self.wfile.write(img_bytes)
                return
            except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
                return
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=404)

        if path == "/api/support/messages":
            mark_read = qs.get("mark_read", ["0"])[0] == "1"
            after_id = _safe_int(qs.get("after_id", ["0"])[0], 0, 0)
            try:
                return self.send_json(get_support_user_messages(mark_read=mark_read, after_id=after_id))
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=502)

        if path == "/api/support/admin/threads":
            fmode = qs.get("filter", ["open"])[0]
            try:
                return self.send_json(admin_list_support_threads(filter_mode=fmode))
            except PermissionError as exc:
                return self.send_json({"error": str(exc)}, status=403)
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=502)

        if path == "/api/support/admin/thread":
            uid = qs.get("uid", [""])[0]
            mark_read = qs.get("mark_read", ["1"])[0] != "0"
            after_id = _safe_int(qs.get("after_id", ["0"])[0], 0, 0)
            try:
                return self.send_json(admin_get_support_thread(uid, mark_read=mark_read, after_id=after_id))
            except PermissionError as exc:
                return self.send_json({"error": str(exc)}, status=403)
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/comments":
            vkey = qs.get("vkey", [""])[0]
            popular = _safe_int(qs.get("popular", ["1"])[0], 1, 0, 1)
            page = _safe_int(qs.get("page", ["1"])[0], 1, 1)
            try:
                return self.send_json(get_video_comments(vkey, popular=popular, page=page))
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=502)

        if path == "/api/subs/ph":
            vkey = qs.get("vkey", [""])[0]
            try:
                return self.send_json(get_ph_subtitles(vkey))
            except Exception as exc:
                return self.send_json({"available": False, "cues": [], "error": str(exc)}, status=502)

        if path == "/api/subs/export_srt":
            vkey = qs.get("vkey", [""])[0]
            local_file = qs.get("file", [""])[0]
            model = qs.get("model", ["base"])[0]
            source = qs.get("source", ["auto"])[0]
            try:
                srt_txt, srt_name = export_subtitles_srt(vkey=vkey, local_file=local_file, model=model, source=source)
                srt_bytes = srt_txt.encode("utf-8")
                self.send_response(200)
                self.send_header("Content-Type", "application/x-subrip; charset=utf-8")
                self.send_header("Content-Disposition", f'attachment; filename="{srt_name}"')
                self.send_header("Content-Length", str(len(srt_bytes)))
                self.end_headers()
                if self.command != "HEAD":
                    self.wfile.write(srt_bytes)
                return
            except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
                return
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=404)

        if path == "/api/subs/ai":
            vkey = qs.get("vkey", [""])[0]
            local_file = qs.get("file", [""])[0]
            model = qs.get("model", ["base"])[0]
            try:
                start = float(qs.get("start", ["0"])[0] or "0")
            except ValueError:
                start = 0.0

            def _is_aborted():
                try:
                    r_ready, _, _ = select.select([self.connection], [], [], 0)
                    if r_ready:
                        peek = self.connection.recv(1, socket.MSG_PEEK)
                        return len(peek) == 0
                except Exception:
                    return True
                return False

            try:
                return self.send_json(
                    get_ai_subtitle_window(
                        vkey=vkey,
                        local_file=local_file,
                        start=start,
                        model=model,
                        cancel_check=_is_aborted,
                    )
                )
            except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
                return
            except Exception as exc:
                record_server_error(path, exc, 502)
                return self.send_json({"error": str(exc)}, status=502)

        if path == "/api/downloads":
            return self.send_json(list_downloads_and_jobs())

        if path == "/api/library/diagnose":
            try:
                return self.send_json(diagnose_offline_library())
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=500)

        if path == "/api/local_thumb":
            safe_th = os.path.basename(qs.get("file", [""])[0] or "")
            th_path = os.path.join(_thumbs_dir(), safe_th)
            if not safe_th or not os.path.isfile(th_path):
                return self.send_json({"error": "Local thumbnail not found"}, status=404)
            try:
                with open(th_path, "rb") as tf:
                    img = tf.read()
                self.send_response(200)
                self.send_header("Content-Type", "image/jpeg")
                self.send_header("Cache-Control", "public, max-age=86400")
                self.send_header("Content-Length", str(len(img)))
                self.end_headers()
                if self.command != "HEAD":
                    self.wfile.write(img)
                return
            except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
                return

        if path == "/api/local_video":
            fname = qs.get("file", [""])[0]
            return self.handle_local_video_stream(fname)

        if path == "/api/hls":
            target = qs.get("url", [""])[0]
            return self.handle_hls_proxy(target)

        if path == "/api/stream":
            target = qs.get("url", [""])[0]
            dl = qs.get("download", [""])[0]
            return self.handle_mp4_stream(target, download_name=dl)

        if path == "/api/thumb":
            target = qs.get("url", [""])[0]
            if not is_allowed_media_host(target):
                return self.send_json({"error": "Disallowed image host"}, status=400)
            try:
                img, th_hdrs = ka_fetch_bytes(
                    target,
                    headers={"Referer": "https://www.pornhub.com/", "Accept-Encoding": "identity"},
                    timeout=10,
                    retries=2,
                )
                ctype = th_hdrs.get("content-type", "image/jpeg")
                self.send_response(200)
                self.send_header("Content-Type", ctype)
                self.send_header("Cache-Control", "public, max-age=3600")
                self.send_header("Content-Length", str(len(img)))
                self.end_headers()
                if self.command != "HEAD":
                    self.wfile.write(img)
                return
            except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
                return
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=502)

        if path.startswith("/api/"):
            return self.send_json({"error": f"Unknown API endpoint: {path}"}, status=404)

        if path == "/favicon.ico":
            fav_svg = (
                b'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 64 64">'
                b'<rect width="64" height="64" rx="12" fill="#0f0f0f"/>'
                b'<rect x="6" y="16" width="52" height="32" rx="6" fill="#ff9000"/>'
                b'<text x="32" y="39" font-family="Arial,sans-serif" font-weight="900" font-size="22" text-anchor="middle" fill="#000">PH</text>'
                b'</svg>'
            )
            try:
                self.send_response(200)
                self.send_header("Content-Type", "image/svg+xml")
                self.send_header("Cache-Control", "public, max-age=86400")
                self.send_header("Content-Length", str(len(fav_svg)))
                self.end_headers()
                if self.command != "HEAD":
                    self.wfile.write(fav_svg)
            except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
                pass
            return

        if path in ("/", "/index.html"):
            idx_path = os.path.join(BASE_DIR, "index.html")
            if os.path.isfile(idx_path):
                try:
                    st = os.stat(idx_path)
                    cache_key = f"{APP_VERSION}:{st.st_mtime}:{st.st_size}"
                    if _INDEX_HTML_CACHE.get("key") != cache_key:
                        raw_html = open(idx_path, "rb").read()
                        _INDEX_HTML_CACHE["key"] = cache_key
                        _INDEX_HTML_CACHE["raw"] = raw_html
                        _INDEX_HTML_CACHE["gz"] = gzip.compress(raw_html, compresslevel=5)
                        _INDEX_HTML_CACHE["etag"] = f'W/"{APP_VERSION}-{int(st.st_mtime)}-{len(raw_html)}"'
                    etag = _INDEX_HTML_CACHE["etag"]
                    if self.headers.get("If-None-Match") == etag:
                        self.send_response(304)
                        self.send_header("ETag", etag)
                        self.send_header("Cache-Control", "no-store, no-cache, must-revalidate, max-age=0")
                        self.end_headers()
                        return
                    use_gz = "gzip" in (self.headers.get("Accept-Encoding") or "").lower()
                    payload = _INDEX_HTML_CACHE["gz"] if use_gz else _INDEX_HTML_CACHE["raw"]
                    self.send_response(200)
                    self.send_header("Content-Type", "text/html; charset=utf-8")
                    self.send_header("ETag", etag)
                    self.send_header("Cache-Control", "no-store, no-cache, must-revalidate, max-age=0")
                    if use_gz:
                        self.send_header("Content-Encoding", "gzip")
                    self.send_header("Content-Length", str(len(payload)))
                    self.end_headers()
                    if self.command != "HEAD":
                        self.wfile.write(payload)
                except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
                    pass
                return

        # SEC1-B1 Security Lockdown: strictly whitelist only /assets/<basename> (never Downloads/* or tools/*!)
        if path.startswith("/assets/"):
            rel_asset = path[len("/assets/"):]
            safe_asset = os.path.basename(rel_asset)
            assets_dir = os.path.join(BASE_DIR, "assets")
            asset_fp = os.path.join(assets_dir, safe_asset)
            if safe_asset and safe_asset == rel_asset and os.path.isfile(asset_fp):
                ext = os.path.splitext(safe_asset)[1].lower()
                mime_map = {
                    ".svg": "image/svg+xml",
                    ".png": "image/png",
                    ".jpg": "image/jpeg",
                    ".jpeg": "image/jpeg",
                    ".webp": "image/webp",
                    ".ico": "image/x-icon",
                }
                ctype = mime_map.get(ext, "application/octet-stream")
                try:
                    data = open(asset_fp, "rb").read()
                    self.send_response(200)
                    self.send_header("Content-Type", ctype)
                    self.send_header("Cache-Control", "public, max-age=86400")
                    self.send_header("Content-Length", str(len(data)))
                    self.end_headers()
                    if self.command != "HEAD":
                        self.wfile.write(data)
                except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
                    pass
                return

        return self.send_json({"error": "Not found"}, status=404)

    def log_message(self, fmt, *args):
        try:
            msg = fmt % args
            if (
                "/api/hls" in msg
                or "/api/stream" in msg
                or "/api/thumb" in msg
                or "/api/downloads" in msg
                or "/api/support/status" in msg
            ):
                return
            sys.stderr.write("[Server] " + msg + "\n")
            sys.stderr.flush()
        except Exception:
            pass


class ExclusiveThreadingHTTPServer(ThreadingHTTPServer):
    daemon_threads = True
    allow_reuse_address = os.name != "nt"

    def server_bind(self):
        if os.name == "nt" and hasattr(socket, "SO_EXCLUSIVEADDRUSE"):
            self.socket.setsockopt(socket.SOL_SOCKET, socket.SO_EXCLUSIVEADDRUSE, 1)
        super().server_bind()

    def handle_error(self, request, client_address):
        # Silence normal browser abort / video-seek socket disconnects (WinError 10053 / 10054 / BrokenPipe)
        _, exc, _ = sys.exc_info()
        if isinstance(exc, (BrokenPipeError, ConnectionResetError, ConnectionAbortedError, socket.timeout)):
            return
        super().handle_error(request, client_address)


_EMBEDDED_SERVER = None
_EMBEDDED_LOCK = threading.Lock()


def start_embedded_server(data_dir="", port=8765):
    """Start the local HTTP server on a background daemon thread (used by Android APK)."""
    global _EMBEDDED_SERVER, PORT, DATA_DIR, IS_ANDROID, DOWNLOADS_DIR, DOWNLOADS_INDEX_PATH, TOOLS_DIR
    with _EMBEDDED_LOCK:
        if _EMBEDDED_SERVER is not None:
            return PORT
        IS_ANDROID = True
        PORT = int(port)
        if data_dir:
            os.environ["PHE_DATA_DIR"] = str(data_dir)
            DATA_DIR = str(data_dir)
            DOWNLOADS_DIR = os.path.join(DATA_DIR, "Downloads")
            DOWNLOADS_INDEX_PATH = os.path.join(DOWNLOADS_DIR, "downloads_index.json")
            TOOLS_DIR = os.path.join(DATA_DIR, "tools")
        os.makedirs(DOWNLOADS_DIR, exist_ok=True)
        srv = ExclusiveThreadingHTTPServer(("127.0.0.1", PORT), AppHandler)
        t = threading.Thread(target=srv.serve_forever, name="PHExplorerServer", daemon=True)
        t.start()
        _EMBEDDED_SERVER = srv
        return PORT


def _reclaim_local_port(port):
    """If an older server.py instance is holding 127.0.0.1:port, shut it down cleanly so start_server.bat never fails."""
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as probe:
        probe.settimeout(0.4)
        if probe.connect_ex(("127.0.0.1", port)) != 0:
            return
    try:
        req = urllib.request.Request(
            f"http://127.0.0.1:{port}/api/shutdown",
            data=b"{}",
            headers={"Content-Type": "application/json"},
            method="POST",
        )
        urllib.request.urlopen(req, timeout=1.5).read()
        time.sleep(0.5)
    except Exception:
        pass
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as probe:
        probe.settimeout(0.3)
        if probe.connect_ex(("127.0.0.1", port)) != 0:
            return
    if os.name == "nt":
        try:
            out = subprocess.check_output(
                ["netstat", "-ano", "-p", "tcp"],
                text=True,
                **_quiet_subprocess_kwargs(),
            )
            my_pid = os.getpid()
            for line in out.splitlines():
                if f"127.0.0.1:{port}" in line and "LISTENING" in line:
                    pid = int(line.strip().split()[-1])
                    if pid != my_pid and pid > 0:
                        subprocess.run(
                            ["taskkill", "/PID", str(pid), "/F"],
                            **_quiet_subprocess_kwargs(),
                        )
            time.sleep(0.4)
        except Exception:
            pass


if __name__ == "__main__":
    os.chdir(BASE_DIR)
    _cleanup_old_staging_files()
    _reclaim_local_port(PORT)
    server = None
    for _attempt in range(12):
        try:
            server = ExclusiveThreadingHTTPServer(("127.0.0.1", PORT), AppHandler)
            break
        except OSError:
            time.sleep(0.3)
    if server is None:
        server = ExclusiveThreadingHTTPServer(("127.0.0.1", PORT), AppHandler)
    url_str = f"http://127.0.0.1:{PORT}"
    print(f"Serving PH-Explorer v{APP_VERSION} at {url_str}", flush=True)
    if "--open-browser" in sys.argv:
        threading.Timer(0.15, lambda: webbrowser.open(url_str)).start()
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nShutting down.", flush=True)
        server.server_close()
