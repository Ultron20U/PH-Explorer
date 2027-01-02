#!/usr/bin/env python3
"""
Local backend, media stream proxy, Turbo Downloader, and static server for PH Explorer.
Endpoints:
  - GET  /api/health           : Health check
  - GET  /api/hottest          : Hottest videos in IP location or chosen country (?cc=...)
  - GET  /api/shorties         : Vertical Shorties feed (?seen=...) with HLS streams & pre-warming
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

import base64
import gzip
import hashlib
import html as html_lib
import http.client
import http.cookiejar
import io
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
from collections import OrderedDict, deque
from concurrent.futures import ThreadPoolExecutor, as_completed
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

PORT = int(os.environ.get("PORT", "8765"))
APP_VERSION = "1.8.1"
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
    or "chaquopy" in os.path.abspath(__file__).lower()
    or any(m == "java" or m.startswith("com.chaquo") for m in sys.modules)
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

_RECENT_ERRORS_LOCK = threading.RLock()
_RECENT_SERVER_ERRORS = []  # last 30 sanitized error dicts


def _sanitize_diag_text(msg):
    s = str(msg or "")
    s = re.sub(r"[A-Za-z]:\\Users\\[^\\/\s\"']+", r"C:\\Users\\<user>", s)
    s = re.sub(r"/(?:home|Users)/[^/\s\"']+", "/home/<user>", s)
    return s[:420]


def record_server_error(endpoint, exc, status=500):
    if isinstance(exc, (BrokenPipeError, ConnectionResetError, ConnectionAbortedError)):
        return
    code = int(getattr(exc, "code", 0) or status or 500)
    ep = str(endpoint or "server")[:80]
    msg = _sanitize_diag_text(exc)
    entry = {
        "ts": int(time.time()),
        "endpoint": ep,
        "where": ep,
        "status": code,
        "type": exc.__class__.__name__,
        "message": msg,
        "error": msg,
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
    raw = str(v_str or "").strip()
    nums = [int(x) for x in re.findall(r"\d+", raw)]
    while len(nums) < 4:
        nums.append(0)
    is_prerelease = bool(re.search(r"-(?:alpha|beta|rc|dev|pre)", raw, re.I))
    # Stable (1) sorts higher than pre-release (0) of the exact same numeric version (e.g. 1.8.0 > 1.8.0-beta)
    return (nums[0], nums[1], nums[2], nums[3], 0 if is_prerelease else 1)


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
        raw_api, _ = ka_fetch_bytes(
            api_url,
            headers={
                "Accept": "application/vnd.github+json",
                "User-Agent": f"PH-Explorer/{APP_VERSION}",
                "Accept-Encoding": "gzip, deflate",
            },
            timeout=6,
            retries=1,
        )
        data = json.loads(raw_api.decode("utf-8", errors="replace"))
        tag_name = str(data.get("tag_name") or "").strip()
        rel_name = str(data.get("name") or tag_name).strip()
        tag_url = str(data.get("html_url") or GITHUB_LATEST_RELEASE_URL).strip()
        published_at = str(data.get("published_at") or "").strip()
    except Exception as exc:
        last_err = str(exc)

    # Zero-rate-limit fallback via GitHub /releases/latest 302 redirect Location header (DoH-aware!)
    if not tag_name:
        px_op = _get_system_proxy_opener(follow_redirects=False)
        try:
            if px_op is not None:
                req = urllib.request.Request(
                    GITHUB_LATEST_RELEASE_URL,
                    headers={"User-Agent": f"PH-Explorer/{APP_VERSION}"},
                )
                try:
                    with px_op.open(req, timeout=6) as resp:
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
            else:
                conn, _ = _ka_checkout("https", "github.com", 443, 6)
                try:
                    conn.request(
                        "GET",
                        f"/{GITHUB_REPO}/releases/latest",
                        headers={"User-Agent": f"PH-Explorer/{APP_VERSION}", "Connection": "close"},
                    )
                    resp = conn.getresponse()
                    loc = resp.getheader("Location") or ""
                    resp.read()
                    m = re.search(r"/releases/tag/([^/?#]+)", loc)
                    if m:
                        tag_name = urllib.parse.unquote(m.group(1)).strip()
                        tag_url = urllib.parse.urljoin("https://github.com", loc)
                    elif resp.status >= 400:
                        last_err = f"HTTP {resp.status}"
                finally:
                    try:
                        conn.close()
                    except Exception:
                        pass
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
_NET_CFG_LOCK = threading.RLock()
_NET_CFG_MEM = None
_DOH_DNS_CACHE = {}  # host -> (ts, ip_str)
_DOH_LOCK = threading.RLock()
_PHNCDN_SYS_DNS_HOSTS = {}  # host -> expire_ts when DoH Geo-POP triggers CDN HTTP 474/403


def _is_phncdn_host(host):
    h = (host or "").strip().lower()
    return h == "phncdn.com" or h.endswith(".phncdn.com")


def _should_bypass_doh_for_cdn(host):
    if not _is_phncdn_host(host):
        return False
    h = host.strip().lower()
    now = time.time()
    with _DOH_LOCK:
        exp = _PHNCDN_SYS_DNS_HOSTS.get(h, 0.0)
        if exp > now:
            return True
        if exp:
            _PHNCDN_SYS_DNS_HOSTS.pop(h, None)
    return False


def _mark_cdn_prefer_system_dns(host, ttl=1200.0):
    if not _is_phncdn_host(host):
        return
    with _DOH_LOCK:
        _PHNCDN_SYS_DNS_HOSTS[host.strip().lower()] = time.time() + ttl


def _net_config_path():
    os.makedirs(DOWNLOADS_DIR, exist_ok=True)
    return os.path.join(DOWNLOADS_DIR, "net_config.json")


def get_net_config():
    global _NET_CFG_MEM
    with _NET_CFG_LOCK:
        if _NET_CFG_MEM is not None:
            return dict(_NET_CFG_MEM)
        p = _net_config_path()
        cfg = {
            "doh_enabled": False,
            "dpi_bypass": False,
            "custom_proxy": "",
            "doh_provider": "cloudflare",
            "swr_feed_cache": True,
        }
        if os.path.isfile(p):
            try:
                with open(p, "r", encoding="utf-8") as f:
                    d = json.load(f)
                if isinstance(d, dict):
                    cfg["doh_enabled"] = bool(d.get("doh_enabled", False))
                    cfg["dpi_bypass"] = bool(d.get("dpi_bypass", False))
                    raw_px = str(d.get("custom_proxy") or "").strip()
                    if raw_px and "://" not in raw_px:
                        raw_px = "http://" + raw_px
                    cfg["custom_proxy"] = raw_px if raw_px.lower().startswith(("http://", "https://")) else ""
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
    if "dpi_bypass" in updates:
        cur["dpi_bypass"] = bool(updates["dpi_bypass"])
    if "custom_proxy" in updates:
        raw_px = str(updates.get("custom_proxy") or "").strip()
        if raw_px:
            if "://" not in raw_px:
                raw_px = "http://" + raw_px
            if not raw_px.lower().startswith(("http://", "https://")):
                raise ValueError("Custom proxy must be an http:// or https:// URL (e.g. http://127.0.0.1:10809)")
        cur["custom_proxy"] = raw_px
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
        _PHNCDN_SYS_DNS_HOSTS.clear()
    _SYS_PROXY_CACHE["ts"] = 0.0
    with _KA_POOL_LOCK:
        old_buckets = list(_KA_POOL.values())
        _KA_POOL.clear()
    for b in old_buckets:
        for _ts, c in b:
            try:
                c.close()
            except Exception:
                pass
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
            try:
                raw_sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            except Exception:
                pass
            if cfg.get("dpi_bypass"):
                tls_sock = _BioDpiTlsSocket(raw_sock, _SSL_CTX, sni_host)
            else:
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


class _BioSocketRawIO(io.RawIOBase):
    """Non-closing RawIOBase view for HTTPResponse.fp so Keep-Alive sockets survive fp.close()."""
    def __init__(self, bio_sock):
        self._s = bio_sock

    def readable(self):
        return True

    def readinto(self, b):
        if self.closed or self._s is None:
            return 0
        return self._s.recv_into(b)

    def close(self):
        self._s = None
        super().close()


class _BioDpiTlsSocket:
    """Pure-stdlib MemoryBIO TLS wrapper that splits TLS ClientHello SNI across fragmented records & TCP packets to defeat ISP DPI without a VPN."""
    def __init__(self, raw_sock, context, server_hostname):
        self._raw = raw_sock
        self._in_bio = ssl.MemoryBIO()
        self._out_bio = ssl.MemoryBIO()
        self._ssl = context.wrap_bio(self._in_bio, self._out_bio, server_hostname=server_hostname)
        self._closed = False
        self._sent_client_hello = False
        self._do_handshake(server_hostname)

    def _send_fragmented_client_hello(self, data, server_hostname):
        if len(data) > 9 and data[0] == 0x16 and data[1] == 0x03:
            rec_ver = data[1:3]
            rec_len = (data[3] << 8) | data[4]
            if 6 < rec_len and (5 + rec_len) <= len(data):
                payload = data[5 : 5 + rec_len]
                tail = data[5 + rec_len :]
                sni_b = (server_hostname or "").encode("ascii", "ignore")
                sni_pos = payload.find(sni_b) if len(sni_b) >= 4 else -1
                mid = (sni_pos + max(1, len(sni_b) // 2)) if sni_pos > 2 else min(max(3, rec_len // 2), 24)
                parts = [payload[:2], payload[2:mid], payload[mid:]]
                recs = [b"\x16" + rec_ver + struct.pack("!H", len(p)) + p for p in parts if p]
                if len(recs) >= 2:
                    self._raw.sendall(recs[0])
                    time.sleep(0.002)
                    self._raw.sendall(recs[1])
                    rest = b"".join(recs[2:]) + tail
                    if rest:
                        self._raw.sendall(rest)
                    return
        self._raw.sendall(data[:2])
        time.sleep(0.002)
        self._raw.sendall(data[2:])

    def _flush_out(self, server_hostname=""):
        out = self._out_bio.read()
        if not out:
            return
        if not self._sent_client_hello:
            self._sent_client_hello = True
            self._send_fragmented_client_hello(out, server_hostname)
        else:
            self._raw.sendall(out)

    def _do_handshake(self, server_hostname):
        while True:
            try:
                self._ssl.do_handshake()
                self._flush_out(server_hostname)
                break
            except ssl.SSLWantReadError:
                self._flush_out(server_hostname)
                enc = self._raw.recv(32768)
                if not enc:
                    self._in_bio.write_eof()
                    raise ssl.SSLEOFError("EOF during Anti-DPI TLS handshake")
                self._in_bio.write(enc)
            except ssl.SSLWantWriteError:
                self._flush_out(server_hostname)

    def sendall(self, data):
        mv = memoryview(data)
        total = len(mv)
        pos = 0
        while pos < total:
            try:
                pos += self._ssl.write(mv[pos:])
                self._flush_out()
            except ssl.SSLWantReadError:
                self._flush_out()
                enc = self._raw.recv(32768)
                if not enc:
                    self._in_bio.write_eof()
                    raise ConnectionResetError("Peer closed TLS socket during write")
                self._in_bio.write(enc)
            except ssl.SSLWantWriteError:
                self._flush_out()

    def send(self, data):
        self.sendall(data)
        return len(data)

    def recv(self, bufsize=16384):
        while True:
            if self._out_bio.pending:
                self._raw.sendall(self._out_bio.read())
            try:
                return self._ssl.read(bufsize)
            except ssl.SSLWantReadError:
                if self._out_bio.pending:
                    self._raw.sendall(self._out_bio.read())
                if self._in_bio.eof:
                    return b""
                enc = self._raw.recv(max(16384, min(65536, bufsize)))
                if not enc:
                    self._in_bio.write_eof()
                    try:
                        return self._ssl.read(bufsize)
                    except (ssl.SSLWantReadError, ssl.SSLEOFError, ssl.SSLZeroReturnError):
                        return b""
                self._in_bio.write(enc)
            except ssl.SSLWantWriteError:
                if self._out_bio.pending:
                    self._raw.sendall(self._out_bio.read())
            except ssl.SSLZeroReturnError:
                return b""

    def recv_into(self, buffer, nbytes=0):
        mv = memoryview(buffer)
        want = nbytes if (nbytes and nbytes < len(mv)) else len(mv)
        if want <= 0:
            return 0
        chunk = self.recv(want)
        n = len(chunk)
        if n:
            mv[:n] = chunk
        return n

    def makefile(self, mode="rb", buffering=-1):
        buf_sz = buffering if (isinstance(buffering, int) and buffering > 1) else 65536
        return io.BufferedReader(_BioSocketRawIO(self), buffer_size=buf_sz)

    def settimeout(self, t):
        self._raw.settimeout(t)

    def gettimeout(self):
        return self._raw.gettimeout()

    def fileno(self):
        return self._raw.fileno()

    def close(self):
        if not self._closed:
            self._closed = True
            try:
                self._raw.close()
            except Exception:
                pass


class _DohHTTPSConnection(http.client.HTTPSConnection):
    """HTTPSConnection supporting DoH IP resolution and/or Anti-DPI TLS ClientHello SNI fragmentation."""
    def __init__(self, host, port=443, resolved_ip="", timeout=12, context=None, used_doh=True, dpi_bypass=False):
        super().__init__(host, port or 443, timeout=timeout, context=context)
        self._resolved_ip = resolved_ip or host
        self._used_doh = bool(used_doh)
        self._dpi_bypass = bool(dpi_bypass)

    def connect(self):
        if self._dpi_bypass and not self._tunnel_host:
            raw_sock = socket.create_connection((self._resolved_ip, self.port), self.timeout)
            try:
                try:
                    raw_sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
                except Exception:
                    pass
                self.sock = _BioDpiTlsSocket(raw_sock, self._context, self.host)
                return
            except ssl.SSLError:
                try:
                    raw_sock.close()
                except Exception:
                    pass
                self.sock = None
            except Exception:
                try:
                    raw_sock.close()
                except Exception:
                    pass
                self.sock = None
                raise
        raw_sock = socket.create_connection((self._resolved_ip, self.port), self.timeout)
        try:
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
        except Exception:
            try:
                raw_sock.close()
            except Exception:
                pass
            self.sock = None
            raise


def _get_system_proxy_opener(follow_redirects=True):
    """Route through user's custom in-app HTTP/HTTPS proxy (Android & Desktop) or OS HTTP/HTTPS proxy (Desktop)."""
    now = time.time()
    if now - _SYS_PROXY_CACHE["ts"] < 30.0:
        if not _SYS_PROXY_CACHE["active"]:
            return None
        return _SYS_PROXY_CACHE["opener"] if follow_redirects else _SYS_PROXY_CACHE["noredir_opener"]
    try:
        custom_px = (get_net_config().get("custom_proxy") or "").strip()
        if custom_px:
            px = {"http": custom_px, "https": custom_px}
        elif IS_ANDROID:
            px = {}
        else:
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


def _ka_checkout(scheme, host, port, timeout, force_system_dns=False):
    ncfg = get_net_config()
    doh_on = (
        False
        if (force_system_dns or _should_bypass_doh_for_cdn(host))
        else bool(ncfg.get("doh_enabled"))
    )
    dpi_on = bool(ncfg.get("dpi_bypass"))
    key = (scheme, host, port, doh_on, dpi_on)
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
        if doh_on or dpi_on:
            target_ip = _resolve_host_via_doh(host, timeout=min(5.0, timeout)) if doh_on else host
            return _DohHTTPSConnection(
                host,
                port or 443,
                resolved_ip=target_ip,
                timeout=timeout,
                context=_SSL_CTX,
                used_doh=doh_on,
                dpi_bypass=dpi_on,
            ), False
        return http.client.HTTPSConnection(host, port or 443, timeout=timeout, context=_SSL_CTX), False
    return http.client.HTTPConnection(host, port or 80, timeout=timeout), False


def _ka_checkin(scheme, host, port, conn):
    if getattr(conn, "sock", None) is None:
        return
    doh_on = bool(getattr(conn, "_used_doh", False))
    dpi_on = bool(getattr(conn, "_dpi_bypass", False))
    key = (scheme, host, port, doh_on, dpi_on)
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
        fresh_attempt = 0
        force_sys_dns = False
        tried_sys_dns_fallback = False
        for _iter in range(retries + 19):
            conn, was_reused = _ka_checkout(scheme, host, port, timeout, force_system_dns=force_sys_dns)
            used_doh_conn = bool(getattr(conn, "_used_doh", False))
            try:
                conn.request("GET", path_q, headers=req_headers)
                resp = conn.getresponse()
                resp_status = resp.status
                resp_headers = {k.lower(): v for k, v in resp.getheaders()}
                if cookie_session is not None and hasattr(resp, "msg") and resp.msg is not None:
                    set_cookies = resp.msg.get_all("Set-Cookie") or []
                body = resp.read()
                if resp_status == 408 and (was_reused or fresh_attempt < retries):
                    try:
                        conn.close()
                    except Exception:
                        pass
                    if not was_reused:
                        fresh_attempt += 1
                    continue
                # If DoH Geo-DNS resolved a non-local phncdn.com POP that rejected the signed token with 474/403, retry via carrier DNS
                if (
                    resp_status in (474, 403)
                    and used_doh_conn
                    and _is_phncdn_host(host)
                    and not tried_sys_dns_fallback
                ):
                    tried_sys_dns_fallback = True
                    force_sys_dns = True
                    try:
                        conn.close()
                    except Exception:
                        pass
                    continue
                if force_sys_dns and resp_status < 400 and _is_phncdn_host(host):
                    _mark_cdn_prefer_system_dns(host)
                conn_hdr = resp_headers.get("connection", "").lower()
                if "close" not in conn_hdr and not resp.will_close:
                    _ka_checkin(scheme, host, port, conn)
                else:
                    conn.close()
                last_exc = None
                break
            except Exception as exc:
                try:
                    conn.close()
                except Exception:
                    pass
                if force_sys_dns and tried_sys_dns_fallback and resp_status in (474, 403):
                    # Carrier DNS also failed (e.g. ISP poisoned phncdn.com too); preserve original HTTP 474/403 status
                    last_exc = None
                    break
                last_exc = exc
                if was_reused:
                    continue
                if fresh_attempt >= retries:
                    break
                fresh_attempt += 1
                time.sleep(0.2 * fresh_attempt)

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


def resolve_hd_thumbnails(vkeys, force_refresh=False):
    """Concurrently fetch fresh HD poster thumbnails for video cards & expired Watch History items."""
    clean_ids = []
    seen = set()
    for raw in vkeys or []:
        vk = re.sub(r"[^a-zA-Z0-9_-]", "", str(raw or "").strip())
        if vk and not vk.startswith("local-") and vk not in seen:
            seen.add(vk)
            clean_ids.append(vk)
        if len(clean_ids) >= 16:
            break

    out = {}
    missing = []
    for vk in clean_ids:
        hit = "" if force_refresh else _get_cached_hd_thumb(vk)
        if hit:
            out[vk] = hit
        else:
            missing.append(vk)

    def _fetch_one(vk):
        # 1. Fast /embed/<vkey> HTML check (flashvars image_url or og:image or poster)
        try:
            e_html = http_get_text(f"https://www.pornhub.com/embed/{urllib.parse.quote(vk)}", timeout=7)
            m = (
                _EMBED_IMG_RE.search(e_html)
                or re.search(r'<meta[^>]+property=["\']og:image["\'][^>]+content=["\']([^"\']+)["\']', e_html, re.I)
                or re.search(r'\bposter=["\'](https?://[^"\']+)["\']', e_html, re.I)
            )
            if m:
                hd_u = html_lib.unescape(m.group(1).replace("\\/", "/").replace("\\u0026", "&")).strip()
                if hd_u.startswith("http"):
                    _record_hd_thumb(vk, hd_u)
                    return vk, hd_u
        except Exception:
            pass
        # 2. Fallback for embed-disabled videos: Webmasters video_by_id JSON
        try:
            wm = http_get_json(
                f"https://www.pornhub.com/webmasters/video_by_id?id={urllib.parse.quote(vk)}",
                timeout=6,
            )
            vobj = (wm or {}).get("video") if isinstance(wm, dict) else None
            if isinstance(vobj, dict):
                fb_u = html_lib.unescape(str(vobj.get("thumb") or vobj.get("default_thumb") or "")).strip()
                if fb_u.startswith("http"):
                    _record_hd_thumb(vk, fb_u)
                    return vk, fb_u
        except Exception:
            pass
        return vk, ""

    if missing:
        with ThreadPoolExecutor(max_workers=min(3, len(missing))) as pool:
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
        name = str((p.get("pornstar_name") if isinstance(p, dict) else p) or "").strip()
        if name and name not in stars:
            stars.append(html_lib.unescape(name))

    tags = []
    for t in v.get("tags") or []:
        tname = str((t.get("tag_name") if isinstance(t, dict) else t) or "").strip()
        if tname and tname not in tags:
            tags.append(html_lib.unescape(tname))

    categories = []
    for c in v.get("categories") or []:
        cname = str((c.get("category") if isinstance(c, dict) else c) or "").strip()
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
        "preview_video": listing_hint.get("preview_video") or _get_cached_preview_url(vid) or "",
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
_THUMB_M_RE = re.compile(r'(?:data-mediumthumb|data-thumb_url|data-image|data-src)="(https?://[^"]+)"')
_IMG_SRC_RE = re.compile(r'<img[^>]+src="(https?://[^"]+)"')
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

        preview_u = html_lib.unescape(preview_m.group(1)).strip() if preview_m else ""
        if vkey and preview_u:
            _record_preview_url(vkey, preview_u)
        items.append(
            {
                "id": vkey,
                "title": html_lib.unescape(title_m.group(1)).strip() if title_m else "",
                "thumb": html_lib.unescape(thumb_m.group(1)).strip() if thumb_m else "",
                "preview_video": preview_u,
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


def _strip_header_menu_uls(raw_html):
    """Strip balanced header/dropdown <ul> blocks (which contain nested sub-menus) before scraping profile video cards."""
    out = raw_html
    ul_tag_re = re.compile(r"<(/?)ul\b[^>]*>", re.I)
    for menu_id in ("headerMainMenu", "hottestMenuSection", "recommMenuSection", "playListHeaderSection"):
        m = re.search(rf'<ul[^>]*\bid="{menu_id}"[^>]*>', out, re.I)
        if not m:
            continue
        depth = 0
        end_pos = None
        for tm in ul_tag_re.finditer(out, m.start()):
            if tm.group(1) == "/":
                depth -= 1
                if depth == 0:
                    end_pos = tm.end()
                    break
            else:
                depth += 1
        if end_pos:
            out = out[: m.start()] + out[end_pos:]
    return out


def _extract_balanced_ul_by_id(raw_html, ul_id):
    """Extract full inner HTML of <ul id="...">...</ul> handling arbitrary nested <ul> tags (e.g. channel/user cards)."""
    m = re.search(rf'<ul[^>]*\bid="{re.escape(ul_id)}"[^>]*>', raw_html, re.I)
    if not m:
        return None
    ul_tag_re = re.compile(r"<(/?)ul\b[^>]*>", re.I)
    depth = 0
    for tm in ul_tag_re.finditer(raw_html, m.start()):
        if tm.group(1) == "/":
            depth -= 1
            if depth == 0:
                return raw_html[m.end() : tm.start()]
        else:
            depth += 1
    return raw_html[m.end() :]


def _detect_pornhub_block_or_age_gate(page_html):
    """Detect HTTP 200 regional age-verification / VPN / Cloudflare interstitial splash pages when 0 video cards parse."""
    low = (page_html or "").lower()
    if not low:
        return "Empty response received from Pornhub."
    if "cf-browser-verification" in low or "<title>just a moment" in low or "attention required! | cloudflare" in low:
        return "Pornhub's anti-bot wall blocked this VPN / Cloudflare WARP IP. Disconnect WARP or switch to a residential network / different VPN server."
    age_markers = (
        "age verification",
        "verify your age",
        "law requires",
        "elected officials",
        "unavailable in your",
        "restricted in your location",
        "access to pornhub is restricted",
    )
    if any(m in low for m in age_markers):
        return "Pornhub returned a regional age-verification block page for this IP/VPN location (common on Cloudflare WARP or restricted US/EU servers). Disconnect WARP or switch VPN country (e.g. Netherlands, Japan, Canada, Switzerland)."
    return ""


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
    if country_code == "WO":
        country_code = "WW"
        country = country or "Worldwide"
    elif not country and country_code:
        country = COUNTRY_NAMES.get(country_code)

    balanced_ul = _extract_balanced_ul_by_id(page_html, "videoCategory")
    search_scope = balanced_ul if balanced_ul is not None else page_html

    return {
        "country": country or "Worldwide",
        "country_code": country_code,
        "trending_pills": [],
        "items": extract_listing_items_from_ul(search_scope),
    }


def parse_traditional_home_html(page_html):
    """Extract localized Hot Porn Videos feed and trending pills from Pornhub's traditional root homepage."""
    country = None
    country_code = ""
    m_hdr = re.search(
        r"Hot(?:test)?\s+Porn\s+Videos(?:\s+in\s+([^<\n\r\"]+?))?\s*(?:<i[^>]*round-flag-([a-z]{2})[^>]*>)?",
        page_html,
        re.I,
    )
    if m_hdr:
        if m_hdr.group(1):
            country = html_lib.unescape(m_hdr.group(1)).strip()
        if m_hdr.group(2):
            country_code = m_hdr.group(2).upper()
    if not country_code:
        cc_match = re.search(r"Hot(?:test)?\s+Porn\s+Videos[\s\S]{0,180}?round-flag-([a-z]{2})", page_html, re.I)
        if not cc_match:
            cc_match = re.search(r"round-flag-([a-z]{2})", page_html, re.I)
        if cc_match:
            country_code = cc_match.group(1).upper()

    if country_code == "WO":
        country_code = "WW"
        country = "Worldwide"
    elif not country and country_code:
        country = COUNTRY_NAMES.get(country_code)

    trending_pills = []
    m_pills = re.search(
        r'<div[^>]*class=["\'][^"\']*trendingPillsContainer[^"\']*["\'][^>]*>([\s\S]{0,8000}?)</ul>',
        page_html,
        re.I,
    )
    if m_pills:
        seen_p = set()
        for raw_a in re.findall(r"<a\b[^>]*>([\s\S]*?)</a>", m_pills.group(1), re.I):
            lbl = html_lib.unescape(re.sub(r"<[^>]+>", "", raw_a)).strip()
            low_l = lbl.lower()
            if lbl and len(lbl) <= 48 and low_l not in seen_p:
                seen_p.add(low_l)
                trending_pills.append(lbl)
                if len(trending_pills) >= 16:
                    break

    balanced_ul = _extract_balanced_ul_by_id(page_html, "singleFeedSection")
    if balanced_ul is None:
        balanced_ul = _extract_balanced_ul_by_id(page_html, "videoCategory")
    if balanced_ul is not None:
        items = extract_listing_items_from_ul(balanced_ul)
    else:
        cleaned = re.sub(
            r'<ul[^>]*\bid=["\'](?:hottestMenuSection|recommMenuSection)["\'][^>]*>[\s\S]*?</ul>',
            "",
            page_html,
            flags=re.I,
        )
        items = extract_listing_items_from_ul(cleaned)

    return {
        "country": country or "Worldwide",
        "country_code": country_code,
        "trending_pills": trending_pills,
        "items": items,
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


def _swr_hottest_path(cc_clean, page=1, feed_style="accurate"):
    safe_cc = re.sub(r"[^a-z0-9]", "", (cc_clean or "auto").lower()) or "auto"
    prefix = "hottest_trad" if feed_style == "traditional" else "hottest"
    return os.path.join(_swr_cache_dir(), f"{prefix}_{safe_cc}_p{int(page)}.json")


def _fetch_and_cache_hottest(cc_clean, page, ck, feed_style="accurate"):
    is_trad = feed_style == "traditional"
    extra_headers = None
    if cc_clean:
        extra_headers = {"Cookie": f"accessAgeDisclaimerPH=1; overwriteCCVal={cc_clean}"}

    if is_trad:
        url = "https://www.pornhub.com/" if page <= 1 else f"https://www.pornhub.com/?page={int(page)}"
        page_html = http_get_text(url, timeout=14, extra_headers=extra_headers)
        parsed = parse_traditional_home_html(page_html)
    else:
        params = {"o": "ht", "page": str(page)}
        if cc_clean and cc_clean != "world":
            params["cc"] = cc_clean
        url = "https://www.pornhub.com/video?" + urllib.parse.urlencode(params)
        page_html = http_get_text(url, timeout=14, extra_headers=extra_headers)
        parsed = parse_hottest_listing_html(page_html)

    items = parsed["items"]
    if not items:
        block_msg = _detect_pornhub_block_or_age_gate(page_html)
        if block_msg:
            raise RuntimeError(block_msg)

    videos = []
    for idx, hint in enumerate(items, start=1):
        api_v = cache_get(f"vid:{hint['id']}", ttl=600) or {}
        norm = normalize_api_video(api_v, listing_hint=hint)
        norm["rank"] = 0 if is_trad else ((page - 1) * max(len(items), 30) + idx)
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
        "feed_style": "traditional" if is_trad else "accurate",
        "country": country_name,
        "country_code": country_code,
        "selected_cc": cc_clean,
        "trending_pills": parsed.get("trending_pills") or [],
        "page": page,
        "count": len(videos),
        "videos": videos,
        "swr_stale": False,
    }
    if videos:
        cache_set(ck, result)
    if page == 1 and videos and get_net_config().get("swr_feed_cache", True):
        try:
            sp = _swr_hottest_path(cc_clean, page, feed_style=result["feed_style"])
            tmp = f"{sp}.{threading.get_ident()}.tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump({"saved_at": int(time.time()), "payload": result}, f, ensure_ascii=False)
            os.replace(tmp, sp)
        except Exception:
            pass
    return result


def get_hottest_videos(page=1, cc="", allow_swr=False, force_live=False, feed_style="accurate"):
    page = max(1, int(page))
    style_clean = "traditional" if str(feed_style or "").strip().lower() == "traditional" else "accurate"
    raw_cc = (cc or "").strip().lower()
    if raw_cc == "world":
        cc_clean = "world"
    else:
        cc_clean = re.sub(r"[^a-z]", "", raw_cc)[:2]

    ck = f"hottest:{style_clean}:{cc_clean}:{page}"
    # Pornhub's traditional root homepage rolls ~56 fresh videos on every visit/refresh, so do not serve stale 5-min RAM cache for it
    if not force_live and style_clean != "traditional":
        cached = cache_get(ck)
        if cached is not None:
            return cached

    if allow_swr and not force_live and page == 1 and get_net_config().get("swr_feed_cache", True):
        sp = _swr_hottest_path(cc_clean, page, feed_style=style_clean)
        if os.path.isfile(sp):
            try:
                with open(sp, "r", encoding="utf-8") as f:
                    disk_obj = json.load(f)
                saved_at = int(disk_obj.get("saved_at") or 0)
                payload = disk_obj.get("payload")
                if isinstance(payload, dict) and payload.get("videos") and (time.time() - saved_at < 86400 * 3):
                    threading.Thread(
                        target=lambda: _safe_bg_refresh_hottest(cc_clean, page, ck, style_clean),
                        daemon=True,
                    ).start()
                    return {**payload, "swr_stale": True, "swr_age_sec": max(0, int(time.time() - saved_at))}
            except Exception:
                pass

    return _fetch_and_cache_hottest(cc_clean, page, ck, feed_style=style_clean)


def _safe_bg_refresh_hottest(cc_clean, page, ck, feed_style="accurate"):
    try:
        _fetch_and_cache_hottest(cc_clean, page, ck, feed_style=feed_style)
    except Exception:
        pass


def _normalize_ph_search_query(raw_query, strip_all_punct=False):
    """Sanitize dashes/underscores/file-extensions that trigger HTTP 404 on Pornhub's /video/search router."""
    s = str(raw_query or "").strip()
    if not s:
        return ""
    s = re.sub(r"\.(?:mp4|mkv|webm|mov|m4v|avi|ts)\s*$", " ", s, flags=re.I)
    s = re.sub(r"[-_\u2010-\u2015\u2212|•·]+", " ", s)
    if strip_all_punct:
        s = re.sub(r"[^\w\s]", " ", s, flags=re.UNICODE)
        s = s.replace("_", " ")
    s = re.sub(r"\s+", " ", s).strip(" -_.,|")
    return s


def search_videos(query, ordering="relevant", period="alltime", page=1, _skip_taste=False):
    page = max(1, int(page))
    q = (query or "").strip()
    if page == 1 and q and not _skip_taste:
        try:
            record_taste_signal("search", {"query": q})
        except Exception:
            pass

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

    if period not in ("daily", "weekly", "monthly", "alltime"):
        period = "alltime"

    vk_match = (
        re.search(r"(?:viewkey=|/embed/|/shorties/)([a-zA-Z0-9_-]+)", q)
        or re.fullmatch(r"(ph[0-9a-f]{11,16}|[0-9a-f]{13})", q, re.I)
    )
    if vk_match and page == 1:
        direct_vk = vk_match.group(1)
        api_v = fetch_video_by_id_cached(direct_vk)
        if api_v:
            norm = normalize_api_video(api_v)
            norm["rank"] = 1
            return {
                "mode": "search",
                "query": q,
                "ordering": ordering,
                "period": period,
                "page": 1,
                "count": 1,
                "related_searches": [],
                "videos": [norm],
            }

    ph_q = _normalize_ph_search_query(q, strip_all_punct=False) or q
    ck = f"search_v3:{ph_q.lower()}:{ordering}:{period}:{page}"
    cached = cache_get(ck)
    if cached is not None:
        return {**cached, "query": q}

    def _run_ph_search_fetch(term):
        params = {"search": term}
        eff_o = o_code
        # Pornhub only applies t= (Today/Week/Month) when paired with o=mv or o=tr
        if period != "alltime" and eff_o not in ("mv", "tr"):
            eff_o = "mv"
        if eff_o:
            params["o"] = eff_o
        if period != "alltime":
            t_map = {"daily": "t", "weekly": "w", "monthly": "m"}
            params["t"] = t_map[period]
        if page > 1:
            params["page"] = str(page)
        url = "https://www.pornhub.com/video/search?" + urllib.parse.urlencode(params)
        return http_get_text(url, timeout=14)

    page_html = ""
    fallback_q = _normalize_ph_search_query(q, strip_all_punct=True)
    try:
        page_html = _run_ph_search_fetch(ph_q)
    except urllib.error.HTTPError as exc:
        if exc.code == 404:
            if fallback_q and fallback_q.lower() != ph_q.lower():
                try:
                    page_html = _run_ph_search_fetch(fallback_q)
                except urllib.error.HTTPError as exc2:
                    if exc2.code == 404:
                        page_html = ""
                    else:
                        raise
            else:
                page_html = ""
        else:
            raise

    balanced_ul = _extract_balanced_ul_by_id(page_html, "videoSearchResult") if page_html else None
    items = extract_listing_items_from_ul(balanced_ul) if balanced_ul else []

    if not items and fallback_q and fallback_q.lower() != ph_q.lower():
        try:
            alt_html = _run_ph_search_fetch(fallback_q)
            alt_ul = _extract_balanced_ul_by_id(alt_html, "videoSearchResult")
            alt_items = extract_listing_items_from_ul(alt_ul) if alt_ul else []
            if alt_items:
                page_html = alt_html
                items = alt_items
        except Exception:
            pass

    videos = []
    for idx, hint in enumerate(items, start=1):
        api_v = cache_get(f"vid:{hint['id']}", ttl=600) or {}
        norm = normalize_api_video(api_v, listing_hint=hint)
        norm["rank"] = (page - 1) * max(len(items), 30) + idx
        videos.append(norm)

    if ordering == "longest" and period != "alltime":
        videos.sort(key=lambda x: x.get("duration_seconds") or 0, reverse=True)

    rel_searches = []
    if page_html:
        rel_sec = re.search(
            r'<ul[^>]*class="[^"]*relatedSearch[^"]*"[^>]*>(.*?)</ul>', page_html, re.S | re.I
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


_AUTOCOMPLETE_LOCK = threading.Lock()


def get_search_autocomplete(query):
    q = _normalize_ph_search_query(query, strip_all_punct=False)
    if len(q) < 2:
        return {"queries": [], "performers": [], "channels": []}

    ck = f"ac:{q.lower()}"
    cached = cache_get(ck, ttl=300)
    if cached is not None:
        return cached

    for _ac_try in range(2):
        now = time.time()
        with _AUTOCOMPLETE_LOCK:
            need_init = (
                not _AUTOCOMPLETE_SESSION["opener"]
                or not _AUTOCOMPLETE_SESSION["token"]
                or now - _AUTOCOMPLETE_SESSION["ts"] > 600
            )
            if need_init:
                op = make_opener()
                home_html = http_get_text("https://www.pornhub.com/", timeout=10, opener=op)
                tok_m = re.search(r'data-token="([^"]+)"', home_html) or re.search(
                    r"token=([a-zA-Z0-9._-]+)", home_html
                )
                _AUTOCOMPLETE_SESSION["opener"] = op
                _AUTOCOMPLETE_SESSION["token"] = tok_m.group(1) if tok_m else ""
                _AUTOCOMPLETE_SESSION["ts"] = now
            sess_op = _AUTOCOMPLETE_SESSION["opener"]
            sess_tok = _AUTOCOMPLETE_SESSION["token"]

        params = {
            "q": q,
            "pornstars": "true",
            "token": sess_tok,
            "alt": "0",
        }
        ac_url = "https://www.pornhub.com/api/v1/video/search_autocomplete?" + urllib.parse.urlencode(
            params
        )
        try:
            raw = http_get_json(
                ac_url,
                timeout=6,
                opener=sess_op,
                extra_headers={
                    "Referer": "https://www.pornhub.com/",
                    "X-Requested-With": "XMLHttpRequest",
                },
            )
            break
        except Exception:
            with _AUTOCOMPLETE_LOCK:
                _AUTOCOMPLETE_SESSION["ts"] = 0
            if _ac_try == 1:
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

    res = {"queries": queries, "performers": performers[:8], "channels": []}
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
                stripped_try = _strip_header_menu_uls(html_try)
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
        if page > 1:
            return {
                "mode": "performer",
                "name": name or (clean_path.split("/")[-1].replace("-", " ").title() if clean_path else "Performer"),
                "path": clean_path or "",
                "kind": "Performer",
                "ph_url": f"https://www.pornhub.com{clean_path}" if clean_path else "https://www.pornhub.com",
                "stats": [],
                "sort": sort,
                "page": page,
                "count": 0,
                "videos": [],
            }
        # Graceful fallback to keyword search on page 1 if performer has no dedicated page
        fallback_q = name or clean_path.split("/")[-1].replace("-", " ")
        srch = search_videos(fallback_q, ordering="mostviewed" if sort == "mostviewed" else "relevant", page=1)
        return {
            "mode": "performer",
            "name": fallback_q.title(),
            "path": "",
            "kind": "Performer",
            "ph_url": f"https://www.pornhub.com/video/search?search={urllib.parse.quote(fallback_q)}",
            "stats": [],
            "sort": sort,
            "page": 1,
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

    # Strip balanced header/menu ULs before extracting profile video cards
    cleaned_html = _strip_header_menu_uls(page_html)
    items = extract_listing_items_from_ul(cleaned_html)

    if not items and page == 1 and (disp_name or name):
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


def _extract_more_replies_map(raw_html):
    """Find all Pornhub viewRepliesBtn buttons and map parent comment_id -> total replies count."""
    out = {}
    for bm in re.finditer(r"(<button[^>]*\bviewRepliesBtn\b[^>]*>)(.*?)</button>", raw_html, re.S | re.I):
        attrs, inner = bm.group(1), bm.group(2)
        ck_m = re.search(r'data-comment-key="([^"]+)"', attrs, re.I)
        if not ck_m:
            ck_m = re.search(r"commentId=([a-zA-Z0-9_-]+)", html_lib.unescape(attrs), re.I)
        if not ck_m:
            continue
        parent_cid = ck_m.group(1).strip()
        lbl_txt = html_lib.unescape(re.sub(r"<[^>]+>", " ", inner)).strip()
        lbl_txt = re.sub(r"\s+", " ", lbl_txt)
        cnt_m = re.search(r"\((\d+)\)", lbl_txt)
        total_rep = int(cnt_m.group(1)) if cnt_m else 0
        out[parent_cid] = {
            "total_replies": total_rep,
            "label": lbl_txt or (f"View All Replies ({total_rep})" if total_rep else "View All Replies"),
        }
    return out


def parse_comments_from_html(raw_html):
    comments = []
    seen_ids = set()
    nested_ranges = _find_nested_reply_ranges(raw_html)
    more_replies_map = _extract_more_replies_map(raw_html)
    last_top_cid = ""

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

        prof_m = re.search(r'href="(/(?:pornstar|model|channels|users)/[a-zA-Z0-9._-]+)"', user_scope)
        profile_path = sanitize_profile_path(prof_m.group(1)) if prof_m else ""

        date_m = re.search(r'<div[^>]*class="date"[^>]*>\s*([^<]+?)\s*</div>', block)
        date_str = html_lib.unescape(date_m.group(1)).strip() if date_m else ""

        msg_m = re.search(
            r'<div[^>]*class="commentMessage"[^>]*>\s*<span>(.*?)</span>\s*(?:<div[^>]*class="actionButtonsBlock"|</div>)',
            block,
            re.S,
        ) or re.search(
            r'<div[^>]*class="commentMessage"[^>]*>\s*<span>(.*?)</span>', block, re.S
        )
        if not msg_m:
            continue
        msg_raw = msg_m.group(1)
        msg_raw = re.sub(r"<br\s*/?>", "\n", msg_raw, flags=re.I)
        msg_clean = html_lib.unescape(re.sub(r"<[^>]+>", "", msg_raw)).strip()
        if "#*T" in msg_clean:
            def _decode_ph_ts_token(ts_m):
                secs = int(ts_m.group(1))
                hh, rem = divmod(secs, 3600)
                mm, ss = divmod(rem, 60)
                return f"{hh}:{mm:02d}:{ss:02d}" if hh > 0 else f"{mm}:{ss:02d}"
            msg_clean = re.sub(r"#\*T(\d+)\*#", _decode_ph_ts_token, msg_clean)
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
        if not is_reply:
            last_top_cid = cid
        elif not parent_id and last_top_cid:
            parent_id = last_top_cid

        more_info = more_replies_map.get(cid) if not is_reply else None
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
                "has_more_replies": bool(more_info),
                "total_replies": int(more_info["total_replies"]) if more_info else 0,
            }
        )

    return comments


def _pick_preferred_raw_hls(raw_hls_map, pref_q=0):
    if not raw_hls_map:
        return ""
    pq = _safe_int(pref_q, 0, 0)
    if pq > 0:
        if pq in raw_hls_map:
            return raw_hls_map[pq]
        below = [q for q in raw_hls_map.keys() if q <= pq]
        if below:
            return raw_hls_map[max(below)]
    return raw_hls_map[max(raw_hls_map.keys())]


def get_video_watch_details(vkey, force_refresh=False, pref_q=0):
    vkey = (vkey or "").strip()
    if not vkey:
        raise ValueError("Missing video id")

    ck = f"watch:{vkey}"
    if force_refresh:
        with _CACHE_LOCK:
            _CACHE.pop(ck, None)
            _M3U8_CACHE.clear()
    else:
        cached = cache_get(ck, ttl=600)
        if cached is not None:
            c_hls = (cached.get("streams") or {}).get("_raw_hls_map") or {}
            target_m3u8 = _pick_preferred_raw_hls(c_hls, pref_q)
            if target_m3u8:
                threading.Thread(target=_prewarm_hls_manifest, args=(target_m3u8, 1, pref_q), daemon=True).start()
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
        try:
            secs = max(0, int(float(fv["video_duration"])))
        except (TypeError, ValueError):
            secs = 0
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

    # Launch remote_media_urls (get_media) fetch in background so it overlaps with HTML parsing
    remote_results = []
    remote_done = threading.Event()
    remote_lock = threading.Lock()

    def _fetch_remote_media_bg():
        try:
            for rm_url in remote_media_urls:
                for _attempt in range(2):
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
                            fmt_i = item.get("format")
                            if fmt_i in ("mp4", "hls") and iq > 0:
                                with remote_lock:
                                    remote_results.append((fmt_i, iq, iu))
                                got_any = True
                        if got_any:
                            break
                    except Exception:
                        time.sleep(0.25)
        finally:
            remote_done.set()

    if remote_media_urls:
        threading.Thread(target=_fetch_remote_media_bg, daemon=True).start()
    else:
        remote_done.set()

    raw_hotspots = fv.get("hotspots") or []
    hotspots = []
    for h in raw_hotspots:
        try:
            hotspots.append(int(h))
        except (TypeError, ValueError):
            pass

    try:
        fv_dur_int = max(0, int(float(fv.get("video_duration") or 0)))
    except (TypeError, ValueError):
        fv_dur_int = 0
    dur_secs = video_info["duration_seconds"] or fv_dur_int
    chapters = parse_action_tags_and_html(fv.get("actionTags") or "", whtml)
    peak_moments = compute_hotspot_peaks(hotspots, dur_secs) if not chapters else []

    rel_ul = _extract_balanced_ul_by_id(whtml, "relatedVideosListing")
    rec_ul = _extract_balanced_ul_by_id(whtml, "recommendedVideosListing")

    rel_hints = extract_listing_items_from_ul(rel_ul) if rel_ul else []
    rec_hints = extract_listing_items_from_ul(rec_ul) if rec_ul else []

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
    has_more_comments = bool(re.search(r"\bshowMoreCommentsBtn\b", whtml))
    if not total_comments:
        total_comments = len(comments)

    un_whtml = whtml.replace("\\/", "/")
    tok_m = (
        re.search(r'/comment/show\?id=(\d+)[^"\']*?[&;]token=([^"\'&\s]+)', un_whtml)
        or re.search(r'/comment/show\?[^"\']*?token=([^"\'&\s]+)[^"\']*?[&;]id=(\d+)', un_whtml)
    )
    can_sort_comments = False
    if tok_m:
        if tok_m.group(1).isdigit():
            numeric_id, comment_token = tok_m.group(1), html_lib.unescape(tok_m.group(2))
        else:
            comment_token, numeric_id = html_lib.unescape(tok_m.group(1)), tok_m.group(2)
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

    # Wait briefly for remote_media_urls if still in flight (tighter budget when HLS is already available)
    if not remote_done.is_set():
        has_hls_now = bool(hls_streams or hls_master_fallbacks)
        remote_done.wait(timeout=2.5 if has_hls_now else 8.0)

    with remote_lock:
        for fmt_i, iq, iu in remote_results:
            if fmt_i == "mp4":
                _record_mp4(iq, iu)
            elif fmt_i == "hls":
                _record_hls(iq, iu)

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
            "_cdn_headers": {
                "Referer": watch_url,
                "Origin": "https://www.pornhub.com",
                "Cookie": opener.header_value(),
            },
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
            "has_more": has_more_comments,
            "page": 1,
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
    # Pre-warm preferred HLS .m3u8 manifest + first media segment in background so hls.js hits RAM (<1ms) immediately on play
    if raw_hls_map:
        target_m3u8 = _pick_preferred_raw_hls(raw_hls_map, pref_q)
        if target_m3u8:
            threading.Thread(target=_prewarm_hls_manifest, args=(target_m3u8, 1, pref_q), daemon=True).start()
    try:
        record_taste_signal("watch", video_info)
    except Exception:
        pass
    return result


def get_shorties_feed(seen_ids=None, count=10, pref_q=0):
    """Fetch Pornhub Shorties vertical feed (2 parallel fetches -> ~10 unique Shorties) & pre-warm top 3 streams."""
    seen = set(x.strip() for x in (seen_ids or []) if x and x.strip())

    def _fetch_shorties_batch():
        nonce = secrets.token_hex(4)
        raw, _ = ka_fetch_bytes(
            f"https://www.pornhub.com/shorties?_={nonce}",
            headers={
                "Cookie": "accessAgeDisclaimerPH=1; age_verified=1",
                "Referer": "https://www.pornhub.com/",
                "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
                "Cache-Control": "no-cache",
            },
            timeout=12,
            retries=2,
        )
        text = raw.decode("utf-8", "ignore")
        jm = re.search(r"JSON_SHORTIES\s*=\s*\[", text)
        if jm:
            lb = text.find("[", jm.start())
        else:
            idx = text.find("JSON_SHORTIES")
            lb = text.find("[", idx) if idx != -1 else -1
        if lb == -1:
            return []
        try:
            arr, _ = json.JSONDecoder().raw_decode(text, lb)
            return arr if isinstance(arr, list) else []
        except Exception:
            return []

    raw_items = []
    last_err = None
    with ThreadPoolExecutor(max_workers=2) as pool:
        futs = [pool.submit(_fetch_shorties_batch) for _ in range(2)]
        for fut in as_completed(futs):
            try:
                raw_items.extend(fut.result() or [])
            except Exception as exc:
                last_err = exc

    if not raw_items and last_err is not None:
        raise last_err

    results = []
    prewarm_targets = []
    local_seen = set(seen)

    for item in raw_items:
        if not isinstance(item, dict):
            continue
        vkey = str(item.get("vkey") or "").strip()
        if not vkey or vkey in local_seen:
            continue
        local_seen.add(vkey)

        hls_list = []
        raw_hls_map = {}
        for md in item.get("mediaDefinitions") or []:
            if not isinstance(md, dict):
                continue
            fmt = (md.get("format") or "").lower()
            vurl = md.get("videoUrl")
            if fmt != "hls" or not vurl or not isinstance(vurl, str) or md.get("remote") or "get_media" in vurl:
                continue
            q_raw = md.get("quality")
            if isinstance(q_raw, (str, int)):
                try:
                    q_int = int(q_raw)
                except ValueError:
                    continue
            elif isinstance(q_raw, list):
                vqs = [int(x) for x in q_raw if str(x).isdigit()]
                q_int = max(vqs) if vqs else 720
            else:
                continue
            if q_int > 0 and q_int not in raw_hls_map:
                raw_hls_map[q_int] = vurl
                hls_list.append(
                    {
                        "quality": q_int,
                        "label": f"{q_int}p" + (" HD" if q_int >= 720 else ""),
                        "url": f"/api/hls?url={urllib.parse.quote(vurl, safe='')}",
                    }
                )

        if not hls_list:
            continue
        hls_list.sort(key=lambda x: x["quality"], reverse=True)

        # Pre-warm the exact rendition matching the user's preferred quality setting (0 = highest available)
        chosen_m3u8 = _pick_preferred_raw_hls(raw_hls_map, pref_q)
        if chosen_m3u8 and len(prewarm_targets) < 3:
            prewarm_targets.append(chosen_m3u8)

        link_url = str(item.get("linkUrl") or "").strip()
        ph_url = (
            f"https://www.pornhub.com{link_url}"
            if link_url.startswith("/")
            else (link_url or f"https://www.pornhub.com/view_video.php?viewkey={urllib.parse.quote(vkey)}")
        )
        uploader = html_lib.unescape(str(item.get("name") or "")).strip() or "Creator"
        uploader_path = sanitize_profile_path(str(item.get("profileUrl") or ""))
        poster = str(item.get("imageUrl") or "").strip()
        if poster:
            _record_hd_thumb(vkey, poster)

        likes_num = _safe_int(item.get("likeNumber"), 0, 0)
        likes_text = str(item.get("likeInfo") or "").strip() or (f"{likes_num:,}" if likes_num else "")

        results.append(
            {
                "id": vkey,
                "vkey": vkey,
                "title": html_lib.unescape(str(item.get("videoTitle") or "")).strip() or "Shortie",
                "poster": poster,
                "thumbnail": poster,
                "likes": likes_num,
                "likes_text": likes_text,
                "dislikes": _safe_int(item.get("dislikeNumber"), 0, 0),
                "favorites_text": str(item.get("favoriteInfo") or "").strip(),
                "comments_count": _safe_int(item.get("commentCount"), 0, 0),
                "uploader": uploader,
                "uploader_avatar": str(item.get("avatar") or "").strip(),
                "uploader_path": uploader_path,
                "uploader_verified": bool(item.get("badges")),
                "is_hd": bool(item.get("isHD")),
                "ph_url": ph_url,
                "shortie_url": str(item.get("shortieUrl") or "").strip(),
                "streams": {
                    "hls": hls_list,
                    "mp4": [],
                },
            }
        )
        if len(results) >= max(4, min(20, int(count or 10))):
            break

    # Background pre-warm manifests + first 2 .ts segments for the first 3 Shorties so playback starts in <50ms
    for target_m3u8 in prewarm_targets:
        threading.Thread(target=_prewarm_hls_manifest, args=(target_m3u8, 2, pref_q), daemon=True).start()

    return {
        "items": results,
        "count": len(results),
    }


def get_video_comments(vkey, popular=1, page=1):
    vkey = (vkey or "").strip()
    popular = 1 if str(popular) in ("1", "true", "True") else 0
    page = max(1, _safe_int(page, 1, 1))

    ck = f"cmts_v2:{vkey}:{popular}:{page}"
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
        return {"items": [], "popular": popular, "page": page, "has_more": False}

    params = {
        "id": sess["numeric_id"],
        "limit": "10",
        "popular": str(popular),
        "page": str(page),
        "what": "video",
        "token": sess["token"],
    }
    if page > 1:
        params["isLoadMoreAjax"] = "1"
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
    top_count = sum(1 for x in items if not x.get("is_reply"))
    has_more = bool(re.search(r"\bshowMoreCommentsBtn\b", body)) or (page > 1 and top_count >= 10)
    res = {"items": items, "popular": popular, "page": page, "has_more": has_more}
    cache_set(ck, res)
    return res


def get_comment_replies(vkey, comment_id):
    """Fetch all nested replies for a Pornhub comment (>2 replies 'View All Replies' expansion)."""
    vkey = (vkey or "").strip()
    comment_id = re.sub(r"[^a-zA-Z0-9_-]", "", str(comment_id or "").strip())
    if not vkey or not comment_id:
        return {"comment_id": comment_id, "items": [], "count": 0}

    ck = f"cmt_rep:{vkey}:{comment_id}"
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
        return {"comment_id": comment_id, "items": [], "count": 0}

    params = {
        "id": sess["numeric_id"],
        "commentId": comment_id,
        "what": "video",
        "token": sess["token"],
        "isLoadMoreAjax": "1",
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
    raw_items = parse_comments_from_html(body)
    items = []
    for it in raw_items:
        if it.get("id") == comment_id:
            continue
        it["is_reply"] = True
        it["parent_id"] = comment_id
        items.append(it)
    res = {"comment_id": comment_id, "items": items, "count": len(items)}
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


def _is_mpegts_file(fpath):
    """Detect raw MPEG-TS container (.ts bytes saved without FFmpeg remux on Android) via 188-byte 0x47 sync bytes."""
    try:
        with open(fpath, "rb") as f:
            head = f.read(377)
        if len(head) >= 189 and head[0] == 0x47 and head[188] == 0x47:
            return True
        if len(head) == 188 and head[0] == 0x47:
            return True
    except Exception:
        pass
    return False


def _build_local_mpegts_vod_m3u8(fname, fpath, duration_sec=0):
    """Build a virtual #EXT-X-BYTERANGE VOD HLS playlist so hls.js can play & seek MPEG-TS files natively without FFmpeg."""
    total_size = os.path.getsize(fpath)
    if total_size <= 0:
        return "#EXTM3U\n#EXT-X-ENDLIST\n"
    seg_bytes = 20000 * 188
    n_segs = max(1, (total_size + seg_bytes - 1) // seg_bytes)
    est_total_dur = float(duration_sec) if duration_sec and duration_sec > 0 else max(8.0, total_size / 320000.0)
    per_seg_dur = max(1.0, est_total_dur / n_segs)
    target_dur = max(2, int(round(per_seg_dur)) + 2)
    q_file = urllib.parse.quote(fname, safe="")
    stream_uri = f"/api/local_video?file={q_file}"

    lines = [
        "#EXTM3U",
        "#EXT-X-VERSION:4",
        "#EXT-X-PLAYLIST-TYPE:VOD",
        f"#EXT-X-TARGETDURATION:{target_dur}",
        "#EXT-X-MEDIA-SEQUENCE:0",
    ]
    offset = 0
    while offset < total_size:
        rem = total_size - offset
        length = min(seg_bytes, rem)
        dur = per_seg_dur * (length / seg_bytes) if length < seg_bytes else per_seg_dur
        lines.append(f"#EXTINF:{max(0.5, dur):.3f},")
        lines.append(f"#EXT-X-BYTERANGE:{length}@{offset}")
        lines.append(stream_uri)
        offset += length
    lines.append("#EXT-X-ENDLIST")
    return "\n".join(lines) + "\n"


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
            is_ts = _is_mpegts_file(fpath)
            q_fname = urllib.parse.quote(fname, safe="")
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
                    "is_mpegts": is_ts,
                    "local_stream_url": f"/api/local_video?file={q_fname}",
                    "local_hls_url": f"/api/local_hls_m3u8?file={q_fname}" if is_ts else "",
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
        "config": get_download_config(),
    }


_DL_CONFIG_LOCK = threading.RLock()
_DL_CONFIG_CACHE = None
_DL_THROTTLE_LOCK = threading.Lock()
_DL_NEXT_ALLOWED_TS = 0.0


def _dl_config_path():
    return os.path.join(DATA_DIR, "downloads_config.json")


def get_download_config():
    global _DL_CONFIG_CACHE
    with _DL_CONFIG_LOCK:
        if _DL_CONFIG_CACHE is not None:
            return dict(_DL_CONFIG_CACHE)
        cfg = {"preset": "turbo", "speed_limit_bps": 0}
        p = _dl_config_path()
        if os.path.isfile(p):
            try:
                with open(p, "r", encoding="utf-8") as f:
                    raw = json.load(f)
                if isinstance(raw, dict):
                    if raw.get("preset") in ("normal", "turbo"):
                        cfg["preset"] = raw["preset"]
                    cfg["speed_limit_bps"] = max(0, _safe_int(raw.get("speed_limit_bps"), 0, 0))
            except Exception:
                pass
        cfg["workers"] = (10 if IS_ANDROID else 16) if cfg["preset"] == "turbo" else (6 if IS_ANDROID else 8)
        _DL_CONFIG_CACHE = cfg
        return dict(cfg)


def update_download_config(payload):
    global _DL_CONFIG_CACHE
    cur = get_download_config()
    preset = str(payload.get("preset") or cur["preset"]).strip().lower()
    if preset not in ("normal", "turbo"):
        preset = "turbo"
    limit_bps = max(0, _safe_int(payload.get("speed_limit_bps"), cur["speed_limit_bps"], 0))
    workers = (10 if IS_ANDROID else 16) if preset == "turbo" else (6 if IS_ANDROID else 8)
    new_cfg = {"preset": preset, "speed_limit_bps": limit_bps, "workers": workers}
    with _DL_CONFIG_LOCK:
        _DL_CONFIG_CACHE = new_cfg
        try:
            os.makedirs(DATA_DIR, exist_ok=True)
            tmp = _dl_config_path() + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump({"preset": preset, "speed_limit_bps": limit_bps}, f)
            os.replace(tmp, _dl_config_path())
        except Exception:
            pass
    return dict(new_cfg)


def _dl_throttle_bytes(n_bytes):
    global _DL_NEXT_ALLOWED_TS
    if n_bytes <= 0:
        return
    cfg = _DL_CONFIG_CACHE
    limit = int(cfg.get("speed_limit_bps") or 0) if cfg else 0
    if limit <= 0:
        return
    dur = float(n_bytes) / float(limit)
    with _DL_THROTTLE_LOCK:
        now = time.perf_counter()
        if _DL_NEXT_ALLOWED_TS < now:
            _DL_NEXT_ALLOWED_TS = now
        wait_s = _DL_NEXT_ALLOWED_TS - now
        _DL_NEXT_ALLOWED_TS += dur
    if wait_s > 0.004:
        time.sleep(min(wait_s, 2.5))


def _update_job_rolling_speed(job, added_bytes):
    now = time.perf_counter()
    samples = job.get("_speed_samples")
    if samples is None:
        samples = deque()
        job["_speed_samples"] = samples
    samples.append((now, added_bytes))
    cutoff = now - 3.5
    while len(samples) > 1 and samples[0][0] < cutoff:
        samples.popleft()
    win_bytes = sum(b for _, b in samples)
    span = max(0.25, now - samples[0][0]) if len(samples) > 1 else max(0.25, time.time() - job.get("_active_started_at", time.time()))
    spd = int(win_bytes / span)
    job["speed_bps"] = spd
    rem = max(0, int(job.get("total_bytes") or 0) - int(job.get("downloaded_bytes") or 0))
    job["eta_seconds"] = int(rem / spd) if (spd > 0 and rem > 0) else 0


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
    cdn_headers = dict(w["streams"].get("_cdn_headers") or {"Referer": f"https://www.pornhub.com/view_video.php?viewkey={vid}"})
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

    # Check if already completed on disk (exact filename or indexed by video_id + quality) to prevent wasteful re-download/overwrite
    with _DOWNLOAD_LOCK:
        existing_file = ""
        if os.path.isfile(final_path) and os.path.getsize(final_path) > 0:
            existing_file = filename
        else:
            for idx_ent in load_downloads_index():
                efn = str(idx_ent.get("filename") or "")
                if (
                    efn
                    and str(idx_ent.get("id") or "") == vid
                    and int(idx_ent.get("quality") or 0) == chosen_q
                    and os.path.isfile(os.path.join(DOWNLOADS_DIR, efn))
                ):
                    existing_file = efn
                    break
        if existing_file:
            ex_fp = os.path.join(DOWNLOADS_DIR, existing_file)
            ex_sz = os.path.getsize(ex_fp)
            return {
                "_already_exists": True,
                "job_id": f"done-{vid}",
                "video_id": vid,
                "title": vinfo["title"],
                "quality": chosen_q,
                "filename": existing_file,
                "thumbnail": vinfo.get("thumbnail") or "",
                "duration": vinfo.get("duration") or "",
                "status": "completed",
                "downloaded_bytes": ex_sz,
                "total_bytes": ex_sz,
                "percent": 100.0,
                "speed_bps": 0,
                "eta_seconds": 0,
                "watch_ready": True,
                "error": "",
            }

        # Check duplicate active/paused job AFTER resolving chosen_q and filename so fallback qualities never double-spawn!
        for existing in _DOWNLOAD_JOBS.values():
            if existing["status"] in ("queued", "starting", "downloading", "paused") and (
                (existing["video_id"] == vid and existing["quality"] == chosen_q)
                or existing["filename"] == filename
            ):
                if existing["status"] == "paused":
                    existing["_pause"] = False
                    existing["_cancel"] = False
                    existing["status"] = "queued"
                    existing["_cdn_url"] = cdn_url
                    existing["_worker_args"] = (existing, cdn_url, existing["_part_path"], existing["_final_path"], vinfo)
                else:
                    return {k: v for k, v in existing.items() if not k.startswith("_")}
                break
        else:
            existing = None
    if existing is not None:
        _pump_download_queue()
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
        "eta_seconds": 0,
        "watch_ready": False,
        "part_stream_url": f"/api/local_part_video?job_id={job_id}",
        "error": "",
        "started_at": time.time(),
        "_active_started_at": time.time(),
        "_cancel": False,
        "_pause": False,
        "_use_hls_dl": use_hls_dl,
        "_cdn_url": cdn_url,
        "_cdn_headers": cdn_headers,
        "_url_fetched_at": time.time(),
        "_part_path": part_path,
        "_final_path": final_path,
        "_vinfo": vinfo,
        "_speed_samples": deque(),
        "_worker_fn": worker_fn,
        "_worker_args": None,
    }
    job["_worker_args"] = (job, cdn_url, part_path, final_path, vinfo)

    with _DOWNLOAD_LOCK:
        _DOWNLOAD_JOBS[job_id] = job

    _write_job_sidecar_meta(part_path, job, vinfo)
    _pump_download_queue()
    return {k: v for k, v in job.items() if not k.startswith("_")}


def _write_job_sidecar_meta(part_path, job, vinfo):
    try:
        meta_file = part_path + ".jobmeta.json"
        tmp = meta_file + ".tmp"
        payload = {
            "job_id": job["job_id"],
            "video_id": job["video_id"],
            "title": job["title"],
            "quality": job["quality"],
            "filename": job["filename"],
            "thumbnail": job.get("thumbnail") or "",
            "duration": job.get("duration") or "",
            "use_hls_dl": bool(job.get("_use_hls_dl")),
            "started_at": job.get("started_at") or time.time(),
            "vinfo": vinfo or {},
        }
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(payload, f, ensure_ascii=False)
        os.replace(tmp, meta_file)
    except Exception:
        pass


def _remove_job_sidecars(part_path, remove_part=False):
    if not part_path:
        return
    targets = [
        part_path + ".resume.json",
        part_path + ".hls_resume.json",
        part_path + ".jobmeta.json",
    ]
    if remove_part:
        targets.insert(0, part_path)
    for p in targets:
        try:
            if os.path.exists(p):
                os.remove(p)
        except OSError:
            pass


def _restore_unfinished_downloads_on_boot():
    """Scan Downloads/ on startup for unfinished .turbo_*.part files & restore them as Paused jobs."""
    try:
        os.makedirs(DOWNLOADS_DIR, exist_ok=True)
        names = os.listdir(DOWNLOADS_DIR)
    except Exception:
        return 0

    part_files = sorted(
        fn for fn in names
        if fn.startswith(".turbo_") and fn.endswith(".mp4.part")
    )
    for fn in names:
        if fn.startswith(".turbo_") and fn.endswith(".mp4.part.jobmeta.json"):
            base_part = fn[: -len(".jobmeta.json")]
            if base_part not in part_files:
                part_files.append(base_part)

    restored = 0
    for part_fn in part_files:
        part_path = os.path.join(DOWNLOADS_DIR, part_fn)
        jm_path = part_path + ".jobmeta.json"
        mp4_res_path = part_path + ".resume.json"
        hls_res_path = part_path + ".hls_resume.json"

        jm = {}
        if os.path.isfile(jm_path):
            try:
                with open(jm_path, "r", encoding="utf-8") as f:
                    jm = json.load(f) or {}
            except Exception:
                jm = {}

        m_fn = re.match(r"^\.turbo_(.+)_(\d+)p\.mp4\.part$", part_fn)
        vid = str(jm.get("video_id") or (m_fn.group(1) if m_fn else "")).strip()
        chosen_q = int(jm.get("quality") or (m_fn.group(2) if m_fn else 1080))
        if not vid:
            continue

        title = str(jm.get("title") or f"Unfinished Video ({vid})").strip()
        safe_title = re.sub(r'[<>:"/\\|?*\x00-\x1f]', "_", title).strip(" .")[:85] or vid
        filename = str(jm.get("filename") or f"{safe_title} ({chosen_q}p).mp4")
        final_path = os.path.join(DOWNLOADS_DIR, filename)

        if os.path.isfile(final_path) and os.path.getsize(final_path) > 0 and not os.path.isfile(part_path):
            _remove_job_sidecars(part_path, remove_part=False)
            continue

        use_hls_dl = bool(jm.get("use_hls_dl") or os.path.isfile(hls_res_path))
        dl_bytes = 0
        tot_bytes = 0
        pct = 0.0
        watch_ready = False

        if not use_hls_dl and os.path.isfile(mp4_res_path):
            try:
                with open(mp4_res_path, "r", encoding="utf-8") as f:
                    rm = json.load(f) or {}
                tot_bytes = int(rm.get("total_bytes") or 0)
                c_sz = int(rm.get("chunk_size") or 1_400_000)
                done_list = [int(i) for i in (rm.get("done") or [])]
                if tot_bytes > 0 and c_sz > 0:
                    n_chunks = (tot_bytes + c_sz - 1) // c_sz
                    done_set = {i for i in done_list if 0 <= i < n_chunks}
                    for i in done_set:
                        s_b = i * c_sz
                        e_b = min(tot_bytes - 1, s_b + c_sz - 1)
                        dl_bytes += (e_b - s_b + 1)
                    pct = round(min(99.9, (dl_bytes / tot_bytes) * 100.0), 1)
                    watch_ready = bool(
                        0 in done_set and (n_chunks == 1 or 1 in done_set) and (n_chunks - 1) in done_set and pct >= 5.0
                    )
            except Exception:
                pass
        elif use_hls_dl and os.path.isfile(hls_res_path):
            try:
                with open(hls_res_path, "r", encoding="utf-8") as f:
                    hm = json.load(f) or {}
                n_parts = max(1, int(hm.get("n_parts") or 1))
                w_idx = max(0, min(n_parts, int(hm.get("written_idx") or 0)))
                dl_bytes = int(hm.get("written_bytes") or (os.path.getsize(part_path) if os.path.isfile(part_path) else 0))
                pct = round(min(99.5, (w_idx / n_parts) * 100.0), 1)
                if w_idx > 0:
                    tot_bytes = int(dl_bytes * (n_parts / w_idx))
                watch_ready = w_idx >= max(3, int(n_parts * 0.06))
            except Exception:
                pass
        elif os.path.isfile(part_path):
            dl_bytes = os.path.getsize(part_path)

        job_id = str(jm.get("job_id") or uuid.uuid4().hex[:10])
        vinfo = jm.get("vinfo") if isinstance(jm.get("vinfo"), dict) and jm["vinfo"].get("id") else {
            "id": vid,
            "title": title,
            "thumbnail": jm.get("thumbnail") or "",
            "duration": jm.get("duration") or "",
        }
        worker_fn = _run_hls_turbo_download_worker if use_hls_dl else _run_turbo_download_worker

        with _DOWNLOAD_LOCK:
            if any(ex.get("video_id") == vid and ex.get("quality") == chosen_q for ex in _DOWNLOAD_JOBS.values()):
                continue
            job = {
                "job_id": job_id,
                "video_id": vid,
                "title": title,
                "quality": chosen_q,
                "filename": filename,
                "thumbnail": jm.get("thumbnail") or vinfo.get("thumbnail") or "",
                "duration": jm.get("duration") or vinfo.get("duration") or "",
                "status": "paused",
                "downloaded_bytes": dl_bytes,
                "total_bytes": tot_bytes,
                "percent": pct,
                "speed_bps": 0,
                "eta_seconds": 0,
                "watch_ready": watch_ready,
                "part_stream_url": f"/api/local_part_video?job_id={job_id}",
                "error": "",
                "started_at": float(jm.get("started_at") or time.time()),
                "_active_started_at": time.time(),
                "_cancel": False,
                "_pause": True,
                "_use_hls_dl": use_hls_dl,
                "_cdn_url": "",
                "_url_fetched_at": 0.0,
                "_part_path": part_path,
                "_final_path": final_path,
                "_vinfo": vinfo,
                "_speed_samples": deque(),
                "_worker_fn": worker_fn,
                "_worker_args": None,
            }
            job["_worker_args"] = (job, "", part_path, final_path, vinfo)
            _DOWNLOAD_JOBS[job_id] = job
            restored += 1
    return restored


def _finalize_completed_download(job, final_path, vinfo):
    _remove_job_sidecars(job.get("_part_path") or "", remove_part=False)
    total_bytes = os.path.getsize(final_path)
    local_th = _cache_remote_thumb_locally(
        job["filename"],
        thumb_url=vinfo.get("poster") or vinfo.get("thumbnail") or "",
        vkey=vinfo.get("id") or "",
    )
    if not local_th:
        dur_hint = int(vinfo.get("duration_seconds") or _parse_duration_str_to_sec(vinfo.get("duration")) or 0)
        local_th = _extract_local_video_thumb(final_path, job["filename"], dur_hint)
    final_thumb = local_th or vinfo.get("thumbnail") or ""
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
                "thumbnail": final_thumb,
                "uploader": vinfo.get("uploader") or "",
                "uploader_path": vinfo.get("uploader_path") or "",
                "stars": vinfo.get("stars") or [],
                "tags": vinfo.get("tags") or [],
                "size_bytes": total_bytes,
                "completed_at": int(time.time()),
            },
        )
        save_downloads_index(entries)


def _pick_hls_child_playlist_url(master_txt, master_url, target_q=1080):
    """Select the child .m3u8 rendition matching target_q from an HLS master playlist."""
    candidates = []
    pending_h = 0
    pending_bw = 0
    for raw_ln in master_txt.splitlines():
        ln = raw_ln.strip()
        if not ln:
            continue
        if ln.startswith("#EXT-X-STREAM-INF:"):
            res_m = re.search(r"RESOLUTION=(\d+)x(\d+)", ln, re.I)
            bw_m = re.search(r"BANDWIDTH=(\d+)", ln, re.I)
            pending_h = min(int(res_m.group(1)), int(res_m.group(2))) if res_m else 0
            if res_m and int(res_m.group(2)) in (2160, 1440, 1080, 720, 480, 360, 240):
                pending_h = int(res_m.group(2))
            pending_bw = int(bw_m.group(1)) if bw_m else 0
        elif not ln.startswith("#"):
            u = urllib.parse.urljoin(master_url, ln)
            if not pending_h:
                qm = re.search(r"(2160|1440|1080|720|480|360|240)[pP]", ln)
                if qm:
                    pending_h = int(qm.group(1))
            candidates.append((pending_h, pending_bw, u))
            pending_h = 0
            pending_bw = 0
    if not candidates:
        return ""
    tq = int(target_q or 1080)
    with_h = [c for c in candidates if c[0] > 0]
    if with_h:
        at_or_below = [c for c in with_h if c[0] <= tq]
        chosen = max(at_or_below, key=lambda x: (x[0], x[1])) if at_or_below else max(with_h, key=lambda x: (x[0], x[1]))
        return chosen[2]
    return max(candidates, key=lambda x: x[1])[2]


def _is_recoverable_cdn_http_error(exc):
    code = int(getattr(exc, "code", 0) or 0)
    if code in (401, 403, 410, 429, 474, 503):
        return True
    s = str(exc or "")
    return bool(re.search(r"\bHTTP(?:\s+Error)?\s+(?:401|403|410|429|474|503)\b", s, re.I))


def _refresh_job_stream_source(job, prefer_hls=False):
    """Re-scrape fresh signed CDN tokens + session cookies for an active/resuming download job."""
    vid = (job.get("video_id") or "").strip()
    if not vid:
        return "", False
    chosen_q = int(job.get("quality") or 1080)
    with _CACHE_LOCK:
        _CACHE.pop(f"watch:{vid}", None)
    w = get_video_watch_details(vid, force_refresh=True, pref_q=chosen_q)
    raw_hls = w["streams"].get("_raw_hls_map") or {}
    raw_mp4 = w["streams"].get("_raw_mp4_map") or {}
    cdn_hdrs = dict(
        w["streams"].get("_cdn_headers")
        or {"Referer": f"https://www.pornhub.com/view_video.php?viewkey={vid}"}
    )
    want_hls = bool(prefer_hls or job.get("_use_hls_dl"))
    if want_hls and raw_hls:
        src_map = raw_hls
        use_hls = True
    elif (not want_hls) and raw_mp4:
        src_map = raw_mp4
        use_hls = False
    elif raw_hls:
        src_map = raw_hls
        use_hls = True
    elif raw_mp4:
        src_map = raw_mp4
        use_hls = False
    else:
        return "", bool(job.get("_use_hls_dl"))

    below = [q for q in src_map.keys() if q <= chosen_q]
    q_key = chosen_q if chosen_q in src_map else (max(below) if below else max(src_map.keys()))
    new_url = src_map[q_key]
    worker_fn = _run_hls_turbo_download_worker if use_hls else _run_turbo_download_worker
    with _DOWNLOAD_LOCK:
        job["_use_hls_dl"] = use_hls
        job["_cdn_url"] = new_url
        job["_cdn_headers"] = cdn_hdrs
        job["_url_fetched_at"] = time.time()
        if not job.get("thumbnail") and w["video"].get("thumbnail"):
            job["thumbnail"] = w["video"]["thumbnail"]
        job["_vinfo"] = w["video"]
        job["_worker_fn"] = worker_fn
        job["_worker_args"] = (job, new_url, job["_part_path"], job["_final_path"], job["_vinfo"])
    _write_job_sidecar_meta(job["_part_path"], job, w["video"])
    return new_url, use_hls


def _run_hls_turbo_download_worker(job, master_or_media_url, part_path, final_path, vinfo, _skip_queue_pump=False):
    dl_cfg = get_download_config()
    WORKERS = dl_cfg["workers"]
    hls_meta_path = part_path + ".hls_resume.json"
    part_fh = None
    cur_master_url = master_or_media_url or job.get("_cdn_url") or ""
    try:
        for heal_pass in range(2):
            hdrs = {"Referer": "https://www.pornhub.com/"}
            if isinstance(job.get("_cdn_headers"), dict):
                hdrs.update(job["_cdn_headers"])
            if not cur_master_url:
                cur_master_url, _ = _refresh_job_stream_source(job, prefer_hls=True)
                if isinstance(job.get("_cdn_headers"), dict):
                    hdrs.update(job["_cdn_headers"])
            if not cur_master_url:
                raise RuntimeError("No HLS stream URL available")

            try:
                mt = http_get_text(cur_master_url, timeout=12, extra_headers=hdrs)
                child_url, ct = cur_master_url, mt
                if "#EXTINF" not in mt:
                    picked = _pick_hls_child_playlist_url(mt, cur_master_url, job.get("quality") or 1080)
                    if not picked:
                        raise RuntimeError("Empty HLS playlist")
                    child_url = picked
                    ct = http_get_text(child_url, timeout=12, extra_headers=hdrs)

                init_m = re.search(r'#EXT-X-MAP:[^\n]*URI="([^"]+)"', ct)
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

                written_idx = 0
                already_bytes = 0
                if os.path.isfile(part_path) and os.path.isfile(hls_meta_path):
                    try:
                        with open(hls_meta_path, "r", encoding="utf-8") as mf:
                            hm = json.load(mf)
                        if hm.get("n_parts") == n_parts and int(hm.get("written_bytes") or 0) == os.path.getsize(part_path):
                            written_idx = max(0, min(n_parts, int(hm.get("written_idx") or 0)))
                            already_bytes = int(hm.get("written_bytes") or 0)
                    except Exception:
                        written_idx = 0
                        already_bytes = 0

                part_fh = open(part_path, "ab" if written_idx > 0 else "wb")

                with _DOWNLOAD_LOCK:
                    job["status"] = "downloading"
                    job["downloaded_bytes"] = already_bytes
                    job["percent"] = round(min(99.5, (written_idx / n_parts) * 100.0), 1)
                    job["_active_started_at"] = time.time()
                    job["_speed_samples"] = deque()

                write_lock = threading.Lock()
                ready_bufs = {}
                next_write = [written_idx]
                done_count = [written_idx]
                cur_workers = min(WORKERS, 2) if heal_pass > 0 else WORKERS
                backpressure = threading.Semaphore(cur_workers * 2)

                def _save_hls_resume():
                    try:
                        tmp_m = hls_meta_path + ".tmp"
                        with open(tmp_m, "w", encoding="utf-8") as mf:
                            json.dump(
                                {"n_parts": n_parts, "written_idx": next_write[0], "written_bytes": part_fh.tell()},
                                mf,
                            )
                        os.replace(tmp_m, hls_meta_path)
                    except Exception:
                        pass

                def fetch_idx(idx_url):
                    idx, u = idx_url
                    if job.get("_cancel") or job.get("_pause"):
                        return 0
                    backpressure.acquire()
                    release_here = True
                    try:
                        if job.get("_cancel") or job.get("_pause"):
                            return 0
                        data, _ = ka_fetch_bytes(u, headers=hdrs, timeout=20, retries=3)
                        sz = len(data)
                        _dl_throttle_bytes(sz)
                        if job.get("_cancel") or job.get("_pause"):
                            return 0
                        flushed_count = 0
                        cur_written_idx = 0
                        cur_written_bytes = 0
                        with write_lock:
                            ready_bufs[idx] = data
                            release_here = False
                            while next_write[0] in ready_bufs:
                                chunk_bytes = ready_bufs.pop(next_write[0])
                                part_fh.write(chunk_bytes)
                                next_write[0] += 1
                                flushed_count += 1
                            cur_written_idx = next_write[0]
                            cur_written_bytes = part_fh.tell()
                            if flushed_count > 0 and (next_write[0] % 8 == 0 or next_write[0] == n_parts):
                                part_fh.flush()
                                _save_hls_resume()
                        for _ in range(flushed_count):
                            backpressure.release()
                        with _DOWNLOAD_LOCK:
                            done_count[0] += 1
                            job["downloaded_bytes"] = cur_written_bytes
                            _update_job_rolling_speed(job, sz)
                            job["percent"] = round(min(99.5, (cur_written_idx / n_parts) * 100.0), 1)
                            if cur_written_idx > 0:
                                job["total_bytes"] = int(cur_written_bytes * (n_parts / cur_written_idx))
                                job["_contiguous_bytes"] = cur_written_bytes
                            if init_url and cur_written_idx >= max(3, int(n_parts * 0.06)):
                                job["watch_ready"] = True
                        return sz
                    finally:
                        if release_here:
                            backpressure.release()

                pending_segs = [(i, all_urls[i]) for i in range(written_idx, n_parts)]
                if pending_segs:
                    with ThreadPoolExecutor(max_workers=cur_workers) as pool:
                        futs = [pool.submit(fetch_idx, item) for item in pending_segs]
                        for fut in as_completed(futs):
                            fut.result()
                            if job.get("_cancel") or job.get("_pause"):
                                break

                if part_fh is not None:
                    try:
                        part_fh.flush()
                        with write_lock:
                            _save_hls_resume()
                        part_fh.close()
                    except Exception:
                        pass
                    part_fh = None
                break
            except Exception as hls_exc:
                if part_fh is not None:
                    try:
                        part_fh.flush()
                        _save_hls_resume()
                        part_fh.close()
                    except Exception:
                        pass
                    part_fh = None
                if (
                    heal_pass == 0
                    and not job.get("_cancel")
                    and not job.get("_pause")
                    and _is_recoverable_cdn_http_error(hls_exc)
                ):
                    refreshed_u, _ = _refresh_job_stream_source(job, prefer_hls=True)
                    if refreshed_u:
                        cur_master_url = refreshed_u
                        time.sleep(0.35)
                        continue
                raise

        if job.get("_cancel"):
            with _DOWNLOAD_LOCK:
                job["status"] = "cancelled"
                job["speed_bps"] = 0
                job["eta_seconds"] = 0
            _remove_job_sidecars(part_path, remove_part=True)
            return

        if job.get("_pause"):
            with _DOWNLOAD_LOCK:
                job["status"] = "paused"
                job["speed_bps"] = 0
                job["eta_seconds"] = 0
            return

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
        if os.path.exists(hls_meta_path):
            try:
                os.remove(hls_meta_path)
            except OSError:
                pass
        _finalize_completed_download(job, final_path, vinfo)

    except Exception as exc:
        if part_fh is not None:
            try:
                part_fh.close()
            except Exception:
                pass
        with _DOWNLOAD_LOCK:
            job["status"] = "error"
            job["error"] = f"{exc} (Click Resume to retry with fresh link)"
            job["speed_bps"] = 0
            job["eta_seconds"] = 0
        record_server_error("hls_turbo_dl", exc)
    finally:
        if part_fh is not None:
            try:
                part_fh.close()
            except Exception:
                pass
        if not _skip_queue_pump:
            _pump_download_queue()


def _run_turbo_download_worker(job, cdn_url, part_path, final_path, vinfo):
    dl_cfg = get_download_config()
    WORKERS = dl_cfg["workers"]
    meta_path = part_path + ".resume.json"
    part_fh = None
    delegated_to_hls = False
    cur_cdn_url = cdn_url or job.get("_cdn_url") or ""

    try:
        for heal_pass in range(2):
            base_hdrs = {
                "Referer": "https://www.pornhub.com/",
                "Accept-Encoding": "identity",
            }
            if isinstance(job.get("_cdn_headers"), dict):
                base_hdrs.update(job["_cdn_headers"])
            if not cur_cdn_url:
                cur_cdn_url, switched_hls = _refresh_job_stream_source(job, prefer_hls=False)
                if switched_hls and cur_cdn_url:
                    delegated_to_hls = True
                    _run_hls_turbo_download_worker(job, cur_cdn_url, part_path, final_path, job.get("_vinfo") or vinfo, _skip_queue_pump=True)
                    return
                if isinstance(job.get("_cdn_headers"), dict):
                    base_hdrs.update(job["_cdn_headers"])

            try:
                probe_hdrs = dict(base_hdrs)
                probe_hdrs["Range"] = "bytes=0-0"
                _, pr_hdrs = ka_fetch_bytes(
                    cur_cdn_url,
                    headers=probe_hdrs,
                    timeout=14,
                    retries=2,
                )
                cr = pr_hdrs.get("content-range") or ""
                m = re.search(r"/(\d+)$", cr)
                total_bytes = int(m.group(1)) if m else int(pr_hdrs.get("content-length") or 0)

                if total_bytes <= 0:
                    raise RuntimeError("Could not determine video byte size from CDN")

                if IS_ANDROID:
                    CHUNK_SIZE = 1_200_000
                elif total_bytes >= 150_000_000 and dl_cfg["preset"] == "turbo":
                    CHUNK_SIZE = 2_600_000
                elif total_bytes >= 50_000_000:
                    CHUNK_SIZE = 1_800_000
                else:
                    CHUNK_SIZE = 1_200_000

                saved_done_raw = None
                if os.path.isfile(part_path) and os.path.getsize(part_path) == total_bytes and os.path.isfile(meta_path):
                    try:
                        with open(meta_path, "r", encoding="utf-8") as mf:
                            mdata = json.load(mf)
                        if mdata.get("total_bytes") == total_bytes and int(mdata.get("chunk_size") or 0) >= 256_000:
                            CHUNK_SIZE = int(mdata["chunk_size"])
                            saved_done_raw = mdata.get("done") or []
                    except Exception:
                        saved_done_raw = None

                ranges = []
                offset = 0
                while offset < total_bytes:
                    end = min(total_bytes - 1, offset + CHUNK_SIZE - 1)
                    ranges.append((offset, end))
                    offset = end + 1

                n_chunks = len(ranges)
                done_indices = set()
                if saved_done_raw is not None:
                    done_indices = {int(i) for i in saved_done_raw if 0 <= int(i) < n_chunks}

                if not done_indices:
                    with open(part_path, "wb") as fp:
                        fp.truncate(total_bytes)

                part_fh = open(part_path, "r+b")

                already_bytes = sum((ranges[i][1] - ranges[i][0] + 1) for i in done_indices)
                with _DOWNLOAD_LOCK:
                    job["total_bytes"] = total_bytes
                    job["downloaded_bytes"] = already_bytes
                    job["percent"] = round(min(99.9, (already_bytes / total_bytes) * 100.0), 1)
                    job["status"] = "downloading"
                    job["_active_started_at"] = time.time()
                    job["_speed_samples"] = deque()

                file_lock = threading.Lock()

                def _persist_resume_bitmap():
                    try:
                        part_fh.flush()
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
                    if job.get("_cancel") or job.get("_pause"):
                        return 0
                    rng_hdrs = dict(base_hdrs)
                    rng_hdrs["Range"] = f"bytes={start_b}-{end_b}"
                    data, _ = ka_fetch_bytes(
                        cur_cdn_url,
                        headers=rng_hdrs,
                        timeout=20,
                        retries=3,
                    )
                    _dl_throttle_bytes(len(data))
                    if job.get("_cancel") or job.get("_pause"):
                        return 0
                    with file_lock:
                        part_fh.seek(start_b)
                        part_fh.write(data)
                        done_indices.add(c_idx)
                        if len(done_indices) % 6 == 0:
                            _persist_resume_bitmap()
                        contig_idx = 0
                        while contig_idx in done_indices:
                            contig_idx += 1
                        contig_bytes = ranges[contig_idx - 1][1] + 1 if contig_idx > 0 else 0
                        head_ok = contig_idx >= min(n_chunks, 2)
                        tail_ok = (n_chunks - 1) in done_indices
                    with _DOWNLOAD_LOCK:
                        job["downloaded_bytes"] += len(data)
                        job["_contiguous_bytes"] = contig_bytes
                        _update_job_rolling_speed(job, len(data))
                        pct = round(min(99.9, (job["downloaded_bytes"] / total_bytes) * 100.0), 1)
                        job["percent"] = pct
                        if head_ok and tail_ok and pct >= 5.0:
                            job["watch_ready"] = True
                    return len(data)

                priority_order = []
                seen_order = set()
                for pidx in [0, 1, 2, 3, max(0, n_chunks - 2), max(0, n_chunks - 1)] + list(range(n_chunks)):
                    if pidx not in seen_order and pidx not in done_indices:
                        seen_order.add(pidx)
                        priority_order.append((pidx, ranges[pidx]))

                cur_workers = min(WORKERS, 2) if heal_pass > 0 else WORKERS
                if priority_order:
                    with ThreadPoolExecutor(max_workers=cur_workers) as pool:
                        futs = [pool.submit(download_range, item) for item in priority_order]
                        for fut in as_completed(futs):
                            fut.result()
                            if job.get("_cancel") or job.get("_pause"):
                                break

                if part_fh is not None:
                    try:
                        with file_lock:
                            _persist_resume_bitmap()
                        part_fh.close()
                    except Exception:
                        pass
                    part_fh = None
                break
            except Exception as mp4_exc:
                if part_fh is not None:
                    try:
                        with file_lock:
                            _persist_resume_bitmap()
                        part_fh.close()
                    except Exception:
                        pass
                    part_fh = None
                if job.get("_cancel") or job.get("_pause"):
                    break
                if _is_recoverable_cdn_http_error(mp4_exc):
                    if heal_pass == 0:
                        refreshed_u, switched_hls = _refresh_job_stream_source(job, prefer_hls=False)
                        if switched_hls and refreshed_u:
                            for p_rm in (meta_path, part_path):
                                try:
                                    if os.path.exists(p_rm):
                                        os.remove(p_rm)
                                except OSError:
                                    pass
                            delegated_to_hls = True
                            _run_hls_turbo_download_worker(job, refreshed_u, part_path, final_path, job.get("_vinfo") or vinfo, _skip_queue_pump=True)
                            return
                        if refreshed_u:
                            cur_cdn_url = refreshed_u
                            time.sleep(0.35)
                            continue
                    # Direct MP4 edge (ev.phncdn.com) still rejecting with HTTP 474/403/410 -> auto-switch to HLS stream!
                    hls_u, is_hls_now = _refresh_job_stream_source(job, prefer_hls=True)
                    if is_hls_now and hls_u:
                        for p_rm in (meta_path, part_path):
                            try:
                                if os.path.exists(p_rm):
                                    os.remove(p_rm)
                            except OSError:
                                pass
                        with _DOWNLOAD_LOCK:
                            job["downloaded_bytes"] = 0
                            job["total_bytes"] = 0
                            job["percent"] = 0.0
                            job["watch_ready"] = False
                            job["_contiguous_bytes"] = 0
                        delegated_to_hls = True
                        _run_hls_turbo_download_worker(job, hls_u, part_path, final_path, job.get("_vinfo") or vinfo, _skip_queue_pump=True)
                        return
                raise

        if job.get("_cancel"):
            with _DOWNLOAD_LOCK:
                job["status"] = "cancelled"
                job["speed_bps"] = 0
                job["eta_seconds"] = 0
            _remove_job_sidecars(part_path, remove_part=True)
            return

        if job.get("_pause"):
            with _DOWNLOAD_LOCK:
                job["status"] = "paused"
                job["speed_bps"] = 0
                job["eta_seconds"] = 0
            return

        os.replace(part_path, final_path)
        if os.path.exists(meta_path):
            try:
                os.remove(meta_path)
            except OSError:
                pass
        _finalize_completed_download(job, final_path, vinfo)

    except Exception as exc:
        if part_fh is not None:
            try:
                part_fh.close()
            except Exception:
                pass
        with _DOWNLOAD_LOCK:
            job["status"] = "error"
            job["error"] = f"{exc} (Click Resume to continue)"
            job["speed_bps"] = 0
            job["eta_seconds"] = 0
        record_server_error("mp4_turbo_dl", exc)
    finally:
        if part_fh is not None:
            try:
                part_fh.close()
            except Exception:
                pass
        if not delegated_to_hls:
            _pump_download_queue()


def pause_turbo_download(job_id):
    with _DOWNLOAD_LOCK:
        job = _DOWNLOAD_JOBS.get(job_id)
        if not job:
            return {"ok": False, "error": "Job not found"}
        if job.get("status") not in ("queued", "starting", "downloading"):
            return {"ok": False, "error": f"Cannot pause job in state {job.get('status')}"}
        was_queued = job.get("status") == "queued"
        job["_pause"] = True
        job["status"] = "paused"
        job["speed_bps"] = 0
        job["eta_seconds"] = 0
    if was_queued:
        _pump_download_queue()
    return {"ok": True}


def resume_turbo_download(job_id):
    with _DOWNLOAD_LOCK:
        job = _DOWNLOAD_JOBS.get(job_id)
        if not job:
            return {"ok": False, "error": "Job not found"}
        if job.get("status") not in ("paused", "error"):
            return {"ok": True}
        vid = job.get("video_id") or ""
        prev_status = job.get("status") or ""
        prev_err = str(job.get("error") or "")
        dl_so_far = int(job.get("downloaded_bytes") or 0)
        was_mp4 = not bool(job.get("_use_hls_dl"))
        err_needs_fresh = bool(re.search(r"\b(?:401|403|404|410|416|429|474|503)\b", prev_err))
        need_refresh = (
            not job.get("_cdn_url")
            or prev_status == "error"
            or err_needs_fresh
            or (time.time() - float(job.get("_url_fetched_at") or 0)) > 900
        )
        prefer_hls_on_resume = bool(
            was_mp4 and dl_so_far == 0 and re.search(r"\b(?:474|403|410)\b", prev_err)
        )

    if need_refresh and vid:
        try:
            _refresh_job_stream_source(job, prefer_hls=prefer_hls_on_resume)
        except Exception as exc:
            with _DOWNLOAD_LOCK:
                if not job.get("_cdn_url"):
                    job["status"] = "error"
                    job["error"] = f"Could not refresh stream link: {exc}"
                    return {"ok": False, "error": job["error"]}

    with _DOWNLOAD_LOCK:
        if not job.get("_cdn_url"):
            job["status"] = "error"
            job["error"] = "Stream link unavailable — retry Resume when online"
            return {"ok": False, "error": job["error"]}
        job["_pause"] = False
        job["_cancel"] = False
        job["error"] = ""
        job["status"] = "queued"
        job["_speed_samples"] = deque()
    _pump_download_queue()
    return {"ok": True}


def cancel_turbo_download(job_id):
    cleanup_part = ""
    with _DOWNLOAD_LOCK:
        job = _DOWNLOAD_JOBS.get(job_id)
        if not job:
            return {"ok": False, "error": "Job not found"}
        prev_st = job.get("status")
        was_queued = prev_st == "queued"
        was_idle = prev_st in ("queued", "paused", "error")
        job["_cancel"] = True
        job["_pause"] = False
        if prev_st != "completed":
            job["status"] = "cancelled"
        if was_idle:
            cleanup_part = job.get("_part_path") or ""
    if cleanup_part:
        _remove_job_sidecars(cleanup_part, remove_part=True)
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
_VIEWKEY_URL_RE = re.compile(r"(?:viewkey=|/embed/|/shorties/)([a-zA-Z0-9_-]{8,24})", re.I)
_VIEWKEY_FILENAME_RE = re.compile(
    r"(?:(?<![a-zA-Z0-9])(ph[0-9a-f]{11,16})(?![a-zA-Z0-9])|[\[\(\{]([0-9a-f]{13})[\]\)\}])",
    re.I,
)
_RES_TAG_RE = re.compile(r"(?<![0-9])(2160|1440|1080|720|480|360|240)[pP](?![a-zA-Z0-9])")


def _match_filename_viewkey(text):
    m = _VIEWKEY_FILENAME_RE.search(str(text or ""))
    return (m.group(1) or m.group(2) or "") if m else ""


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
    s = re.sub(r"[\[\(\{]\s*[0-9a-f]{13}\s*[\]\)\}]", " ", s, flags=re.I)
    s = re.sub(r"(?:^|[\s._-])(?:x264|x265|h264|hevc|aac|mp4|webrip|web-dl)(?=$|[\s._-])", " ", s, flags=re.I)
    s = s.replace("_", " ")
    if "-" in s and s.count(" ") <= s.count("-"):
        s = re.sub(r"[-]+", " ", s)
    else:
        s = re.sub(r"\s*[-–—]+\s*", " ", s)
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
    guessed_vk = _match_filename_viewkey(fname)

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


def _cleanup_old_staging_files(force_all=False, target_path=""):
    removed = 0
    try:
        st_dir = os.path.abspath(_staging_dir())
        if target_path:
            abs_t = os.path.abspath(str(target_path).strip())
            if (
                os.path.normcase(os.path.dirname(abs_t)) == os.path.normcase(st_dir)
                and os.path.isfile(abs_t)
            ):
                try:
                    os.remove(abs_t)
                    removed += 1
                except OSError:
                    pass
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
        "files": items,
    }


def batch_import_folder_videos(payload):
    paths = payload.get("paths") or []
    if not isinstance(paths, list) or not paths:
        raise ValueError("Select at least one video file to import")
    transfer_mode = "move" if str(payload.get("transfer_mode") or "copy").lower() == "move" else "copy"
    gen_thumbs = bool(
        payload["generate_thumbs"]
        if "generate_thumbs" in payload
        else payload.get("generate_local_thumb", True)
    )
    fetch_ph = bool(
        payload["fetch_ph_meta"]
        if "fetch_ph_meta" in payload
        else payload.get("auto_fetch_ph", True)
    )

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
    if (thumb_val.startswith("http") or ph_id) and not thumb_val.startswith("/api/local_thumb"):
        cached_th = _cache_remote_thumb_locally(dest_fname, thumb_url=thumb_val, vkey=ph_id)
        if cached_th:
            thumb_val = cached_th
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
        prev_prog_sec = int((prev_entry or {}).get("progress_sec") or 0)
        dur_secs_val = int(
            probe.get("duration_seconds")
            or _parse_duration_str_to_sec(dur_val)
            or (prev_entry or {}).get("duration_seconds")
            or 0
        )
        record = {
            "filename": dest_fname,
            "id": final_id,
            "title": title_val,
            "quality": quality_val,
            "duration": dur_val,
            "duration_seconds": dur_secs_val,
            "progress_sec": prev_prog_sec,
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

    is_ts = _is_mpegts_file(dest_path)
    q_dest = urllib.parse.quote(dest_fname, safe="")
    return {
        "ok": True,
        "item": {
            **record,
            "has_index_meta": True,
            "is_mpegts": is_ts,
            "local_stream_url": f"/api/local_video?file={q_dest}",
            "local_hls_url": f"/api/local_hls_m3u8?file={q_dest}" if is_ts else "",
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


def _needs_local_thumb_cache(thumb_str):
    """True when a downloaded video's thumbnail is missing, broken, or still pointing at an expiring remote CDN URL."""
    t = str(thumb_str or "").strip()
    if not t:
        return True
    if t.startswith("/api/local_thumb"):
        return _is_thumb_broken_or_empty(t)
    return True


def _cache_remote_thumb_locally(video_filename, thumb_url="", vkey=""):
    """Download & permanently save a video's thumbnail JPEG into Downloads/.thumbs/ so it works 100% offline forever."""
    if not video_filename:
        return ""
    th_name = _thumb_filename_for_video(video_filename)
    out_jpg = os.path.join(_thumbs_dir(), th_name)
    candidates = []
    vk = _extract_viewkey_any(vkey) or _match_filename_viewkey(video_filename)
    if vk:
        try:
            hd_map = (resolve_hd_thumbnails([vk], force_refresh=False) or {}).get("thumbs") or {}
            if hd_map.get(vk):
                candidates.append(hd_map[vk])
        except Exception:
            pass
    clean_u = str(thumb_url or "").strip()
    if clean_u.startswith(("http://", "https://")) and clean_u not in candidates:
        candidates.append(clean_u)
    if vk and not candidates:
        try:
            hd_map2 = (resolve_hd_thumbnails([vk], force_refresh=True) or {}).get("thumbs") or {}
            if hd_map2.get(vk):
                candidates.append(hd_map2[vk])
        except Exception:
            pass

    for u in candidates:
        try:
            img_bytes, _ = ka_fetch_bytes(
                u,
                headers={"Referer": "https://www.pornhub.com/", "Accept": "image/jpeg,image/webp,image/png,image/*,*/*;q=0.8"},
                timeout=10,
                retries=2,
            )
            if img_bytes and len(img_bytes) > 600 and (
                img_bytes.startswith(b"\xff\xd8")
                or img_bytes.startswith(b"\x89PNG")
                or b"WEBP" in img_bytes[:16]
            ):
                tmp_p = out_jpg + ".tmp"
                with open(tmp_p, "wb") as out_f:
                    out_f.write(img_bytes)
                os.replace(tmp_p, out_jpg)
                ver = int(os.path.getmtime(out_jpg))
                return f"/api/local_thumb?file={urllib.parse.quote(th_name, safe='')}&v={ver}"
        except Exception:
            continue
    return ""


def heal_local_thumb_for_video(video_filename):
    """On-demand thumbnail healer for existing Offline Library entries whose remote CDN poster expired."""
    safe_fn = os.path.basename(str(video_filename or "").strip())
    if not safe_fn:
        return ""
    th_name = _thumb_filename_for_video(safe_fn)
    th_path = os.path.join(_thumbs_dir(), th_name)
    if os.path.isfile(th_path) and os.path.getsize(th_path) > 600:
        ver = int(os.path.getmtime(th_path))
        local_url = f"/api/local_thumb?file={urllib.parse.quote(th_name, safe='')}&v={ver}"
    else:
        entries = load_downloads_index()
        rec = next((e for e in entries if e.get("filename") == safe_fn), None) or {}
        vk = _extract_viewkey_any(rec.get("id") or "") or _match_filename_viewkey(safe_fn)
        local_url = _cache_remote_thumb_locally(safe_fn, thumb_url=rec.get("thumbnail") or "", vkey=vk)
        if not local_url:
            fpath = os.path.join(DOWNLOADS_DIR, safe_fn)
            dur_s = int(rec.get("duration_seconds") or _parse_duration_str_to_sec(rec.get("duration")) or 0)
            local_url = _extract_local_video_thumb(fpath, safe_fn, dur_s)
    if local_url:
        with _DOWNLOAD_LOCK:
            entries = load_downloads_index()
            changed = False
            for e in entries:
                if e.get("filename") == safe_fn and e.get("thumbnail") != local_url:
                    e["thumbnail"] = local_url
                    changed = True
            if changed:
                save_downloads_index(entries)
    return th_path if (local_url and os.path.isfile(th_path)) else ""


def save_library_canvas_thumb(payload):
    """Save a client-captured <video> canvas JPEG thumbnail (works 100% offline even on Android without FFmpeg)."""
    safe_fn = os.path.basename(str((payload or {}).get("filename") or "").strip())
    data_url = str((payload or {}).get("data_url") or "").strip()
    if not safe_fn or "," not in data_url:
        raise ValueError("Missing filename or image data")
    raw_b64 = data_url.split(",", 1)[1]
    img_bytes = base64.b64decode(raw_b64)
    if len(img_bytes) < 400 or len(img_bytes) > 4 * 1024 * 1024:
        raise ValueError("Invalid thumbnail image size")
    th_name = _thumb_filename_for_video(safe_fn)
    out_jpg = os.path.join(_thumbs_dir(), th_name)
    tmp_p = out_jpg + ".tmp"
    with open(tmp_p, "wb") as f:
        f.write(img_bytes)
    os.replace(tmp_p, out_jpg)
    ver = int(os.path.getmtime(out_jpg))
    local_url = f"/api/local_thumb?file={urllib.parse.quote(th_name, safe='')}&v={ver}"
    with _DOWNLOAD_LOCK:
        entries = load_downloads_index()
        changed = False
        for e in entries:
            if e.get("filename") == safe_fn:
                e["thumbnail"] = local_url
                changed = True
        if changed:
            save_downloads_index(entries)
    return {"ok": True, "thumbnail": local_url}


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
            vk = _extract_viewkey_any(meta.get("id") or "") or _match_filename_viewkey(fn)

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
            "duration_seconds": int(prev.get("duration_seconds") or 0),
            "progress_sec": int(prev.get("progress_sec") or 0),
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
            fn_vk = _match_filename_viewkey(fn)
            if fn_vk:
                vk = fn_vk
                rec["id"] = vk

        need_probe = do_probe and (not rec["duration"] or rec["quality"] <= 0 or rec["duration_seconds"] <= 0)
        if need_probe or (do_gen_thumbs and not rec["thumbnail"]):
            try:
                pr = _probe_video_file(fpath)
                probe_cache[fn] = pr
                if need_probe:
                    if not rec["duration"] and pr["duration"]:
                        rec["duration"] = pr["duration"]
                    if rec["duration_seconds"] <= 0 and pr.get("duration_seconds"):
                        rec["duration_seconds"] = int(round(pr["duration_seconds"]))
                    if rec["quality"] <= 0 and pr["quality"] > 0:
                        rec["quality"] = pr["quality"]
                    stats["probed_files"] += 1
            except Exception:
                pass
        if rec["duration_seconds"] <= 0 and rec["duration"]:
            rec["duration_seconds"] = _parse_duration_str_to_sec(rec["duration"])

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

            need_local_th = _needs_local_thumb_cache(rec["thumbnail"])
            need_ph = (
                matched_via_search
                or not rec["thumbnail"]
                or need_local_th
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
                fresh_remote_th = vi.get("poster") or vi.get("thumbnail") or ""
                if fresh_remote_th and (not rec["thumbnail"] or _needs_local_thumb_cache(rec["thumbnail"])):
                    rec["thumbnail"] = fresh_remote_th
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

    # Permanently cache remote thumbnails locally into Downloads/.thumbs/ (and extract FFmpeg frames if still missing)
    for fn in disk_mp4s:
        rec = records_by_file[fn]
        if _needs_local_thumb_cache(rec["thumbnail"]):
            vk_cur = _extract_viewkey_any(rec["id"]) or _match_filename_viewkey(fn)
            cached_th = _cache_remote_thumb_locally(fn, thumb_url=rec["thumbnail"], vkey=vk_cur)
            if cached_th:
                rec["thumbnail"] = cached_th
                stats["generated_local_thumbs"] += 1
            elif rec["thumbnail"].startswith("http"):
                # Remote URL is dead/expired — clear it so frame generator or client canvas healer takes over
                rec["thumbnail"] = ""
        if do_gen_thumbs and not rec["thumbnail"]:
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
# v1.8.1: UNIVERSAL CARD PREVIEW RESOLVER, SILENT OTA HOT-PATCH, AI TASTE
#         PERSONALIZATION ENGINE & DISK-BACKED UI THEME STUDIO
# ============================================================================
_PREVIEW_CACHE_LOCK = threading.RLock()
_PREVIEW_URL_CACHE = OrderedDict()


def _record_preview_url(vkey, url):
    vk = str(vkey or "").strip()
    u = str(url or "").strip()
    if not vk or not u.startswith(("http://", "https://")):
        return
    with _PREVIEW_CACHE_LOCK:
        _PREVIEW_URL_CACHE[vk] = (time.time(), u)
        _PREVIEW_URL_CACHE.move_to_end(vk)
        while len(_PREVIEW_URL_CACHE) > (300 if IS_ANDROID else 1200):
            _PREVIEW_URL_CACHE.popitem(last=False)


def _get_cached_preview_url(vkey, ttl=5400):
    vk = str(vkey or "").strip()
    if not vk:
        return ""
    with _PREVIEW_CACHE_LOCK:
        hit = _PREVIEW_URL_CACHE.get(vk)
        if hit and (time.time() - hit[0] < ttl):
            return hit[1]
    return ""


def resolve_video_preview_url(vkey, force_refresh=False):
    """Resolve a fast, clear highlight-reel mediabook (.webm/.mp4) or lightweight MP4 preview URL for any video card."""
    vk = re.sub(r"[^a-zA-Z0-9_-]", "", str(vkey or "").strip())
    if not vk or vk.startswith("local-"):
        return ""
    if not force_refresh:
        cached = _get_cached_preview_url(vk)
        if cached:
            return cached

    # 1. Fast HTML search lookup by viewkey — extracts the official multi-scene highlight mediabook
    try:
        s_html = http_get_text(
            f"https://www.pornhub.com/video/search?search={urllib.parse.quote(vk)}",
            timeout=8,
        )
        card_m = re.search(
            rf'data-video-vkey="{re.escape(vk)}"[^>]*>.*?data-mediabook="([^"]+)"',
            s_html,
            re.S,
        )
        if not card_m:
            card_m = re.search(
                rf'data-mediabook="([^"]+)"[^>]*data-video-vkey="{re.escape(vk)}"',
                s_html,
                re.S,
            )
        if card_m:
            mb_u = html_lib.unescape(card_m.group(1)).strip()
            if mb_u.startswith("http"):
                _record_preview_url(vk, mb_u)
                return mb_u
        for item in extract_listing_items_from_ul(s_html):
            if item.get("id") == vk and item.get("preview_video"):
                return item["preview_video"]
    except Exception:
        pass

    # 2. Watch page fallback: check scrub preview or lowest-overhead direct MP4 stream
    try:
        w = get_video_watch_details(vk)
        streams = (w or {}).get("streams") or {}
        scrub_u = str(streams.get("scrub_preview_mp4") or "").strip()
        if scrub_u.startswith("/api/stream?url="):
            raw_u = urllib.parse.unquote(scrub_u.split("url=", 1)[1])
            if raw_u.startswith("http"):
                _record_preview_url(vk, raw_u)
                return raw_u
        raw_mp4 = streams.get("_raw_mp4_map") or {}
        for q_pref in (480, 720, 240):
            if raw_mp4.get(q_pref):
                _record_preview_url(vk, raw_mp4[q_pref])
                return raw_mp4[q_pref]
    except Exception:
        pass
    return ""


# --- SILENT REMOTE OTA HOT-PATCH ENGINE ($0 GitHub ota-hotpatch branch) ---
_OTA_LOCK = threading.RLock()
_OTA_BRANCH = "ota-hotpatch"
_OTA_LAST_CHECK_TS = 0.0


def _base_app_version(ver_str=None):
    raw = str(ver_str or APP_VERSION).strip().lstrip("vV")
    return re.split(r"[-+]", raw, maxsplit=1)[0].strip()


def _ota_dir():
    d = os.path.join(DATA_DIR, "ota_patch")
    os.makedirs(d, exist_ok=True)
    return d


def _ota_state_path():
    return os.path.join(_ota_dir(), "ota_state.json")


def _load_ota_state_unlocked():
    p = _ota_state_path()
    default_st = {
        "enabled": True,
        "base_version": _base_app_version(),
        "applied_patch_id": "",
        "patch_number": 0,
        "note": "",
        "applied_at": 0,
        "files": [],
        "pending_server_restart": False,
    }
    if os.path.isfile(p):
        try:
            with open(p, "r", encoding="utf-8") as f:
                d = json.load(f)
            if isinstance(d, dict):
                saved_base = str(d.get("base_version") or "").strip()
                if saved_base and saved_base != _base_app_version():
                    for fn in ("index.html", "server.py", "server.py.base.bak", ".boot_crash_guard"):
                        fp = os.path.join(_ota_dir(), fn)
                        if os.path.isfile(fp):
                            try:
                                os.remove(fp)
                            except OSError:
                                pass
                    default_st["enabled"] = bool(d.get("enabled", True))
                    _save_ota_state_unlocked(default_st)
                    return default_st
                default_st.update({
                    "enabled": bool(d.get("enabled", True)),
                    "applied_patch_id": str(d.get("applied_patch_id") or ""),
                    "patch_number": int(d.get("patch_number") or 0),
                    "note": str(d.get("note") or ""),
                    "applied_at": int(d.get("applied_at") or 0),
                    "files": list(d.get("files") or []),
                    "pending_server_restart": bool(d.get("pending_server_restart", False)),
                })
        except Exception:
            pass
    return default_st


def _save_ota_state_unlocked(st):
    p = _ota_state_path()
    tmp = p + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(st, f, indent=2)
    os.replace(tmp, p)


def _active_index_html_path():
    """Return OTA hot-patched index.html if active & valid for this base version, else bundled BASE_DIR/index.html."""
    base_idx = os.path.join(BASE_DIR, "index.html")
    # On the creator's local git dev workspace, always serve the live edited BASE_DIR/index.html
    if (not IS_ANDROID) and DATA_DIR == BASE_DIR and os.path.isdir(os.path.join(BASE_DIR, ".git")) and _official_admin_key():
        return base_idx
    try:
        with _OTA_LOCK:
            st = _load_ota_state_unlocked()
        if st.get("enabled") and st.get("applied_patch_id"):
            ota_idx = os.path.join(_ota_dir(), "index.html")
            if os.path.isfile(ota_idx) and os.path.getsize(ota_idx) > 4096:
                return ota_idx
    except Exception:
        pass
    return base_idx


def get_ota_status():
    with _OTA_LOCK:
        st = _load_ota_state_unlocked()
    return {
        "ok": True,
        "enabled": st["enabled"],
        "app_version": APP_VERSION,
        "base_version": _base_app_version(),
        "applied_patch_id": st["applied_patch_id"],
        "patch_number": st["patch_number"],
        "note": st["note"],
        "applied_at": st["applied_at"],
        "files": st["files"],
        "pending_server_restart": st["pending_server_restart"],
        "active_index_ota": _active_index_html_path() != os.path.join(BASE_DIR, "index.html"),
        "is_master_admin": bool(_official_admin_key()) and not IS_ANDROID,
    }


def set_ota_enabled(enabled):
    with _OTA_LOCK:
        st = _load_ota_state_unlocked()
        st["enabled"] = bool(enabled)
        _save_ota_state_unlocked(st)
    with _CACHE_LOCK:
        _INDEX_HTML_CACHE.clear()
    return get_ota_status()


_OTA_APPLY_LOCK = threading.Lock()


def reset_local_ota_patches():
    with _OTA_LOCK:
        st = _load_ota_state_unlocked()
        odir = _ota_dir()
        bak_srv = os.path.join(odir, "server.py.base.bak")
        is_dev_git_repo = (not IS_ANDROID) and os.path.isdir(os.path.join(BASE_DIR, ".git"))
        if (not IS_ANDROID) and (not is_dev_git_repo) and os.path.isfile(bak_srv):
            root_srv = os.path.join(BASE_DIR, "server.py")
            tmp_restore = root_srv + ".restore.tmp"
            try:
                shutil.copy2(bak_srv, tmp_restore)
                os.replace(tmp_restore, root_srv)
            except OSError:
                try:
                    if os.path.isfile(tmp_restore):
                        os.remove(tmp_restore)
                except OSError:
                    pass
        for fn in ("index.html", "server.py", "server.py.base.bak", ".boot_crash_guard"):
            fp = os.path.join(odir, fn)
            if os.path.isfile(fp):
                try:
                    os.remove(fp)
                except OSError:
                    pass
        st["applied_patch_id"] = ""
        st["patch_number"] = 0
        st["note"] = ""
        st["applied_at"] = 0
        st["files"] = []
        st["pending_server_restart"] = False
        _save_ota_state_unlocked(st)
    with _CACHE_LOCK:
        _INDEX_HTML_CACHE.clear()
    return get_ota_status()


def check_and_apply_ota_hotpatch(force=False):
    """Silently check GitHub ota-hotpatch branch for verified SHA-256 micro-patches matching current base version."""
    global _OTA_LAST_CHECK_TS
    if (not IS_ANDROID) and (not force) and DATA_DIR == BASE_DIR and os.path.isdir(os.path.join(BASE_DIR, ".git")) and _official_admin_key():
        return {"ok": True, "skipped": True, "reason": "dev_workspace", "status": get_ota_status()}
    with _OTA_APPLY_LOCK:
        return _check_and_apply_ota_hotpatch_locked(force=force)


def _check_and_apply_ota_hotpatch_locked(force=False):
    global _OTA_LAST_CHECK_TS
    now = time.time()
    skip_reason = ""
    with _OTA_LOCK:
        st = _load_ota_state_unlocked()
        if not st.get("enabled") and not force:
            skip_reason = "disabled"
        elif not force and (now - _OTA_LAST_CHECK_TS < 300):
            skip_reason = "cached"
        else:
            _OTA_LAST_CHECK_TS = now
    if skip_reason == "disabled":
        return {"ok": True, "skipped": True, "reason": "disabled", "status": get_ota_status()}
    if skip_reason == "cached":
        return {"ok": True, "cached": True, "updated": False, "status": get_ota_status()}

    manifest_url = f"https://raw.githubusercontent.com/{GITHUB_REPO}/{_OTA_BRANCH}/manifest.json?t={int(now)}"
    try:
        raw_m, _ = ka_fetch_bytes(
            manifest_url,
            headers={"User-Agent": f"PH-Explorer/{APP_VERSION}", "Cache-Control": "no-cache"},
            timeout=8,
            retries=1,
        )
        manifest = json.loads(raw_m.decode("utf-8", "replace"))
    except urllib.error.HTTPError as he:
        if he.code == 404:
            return {"ok": True, "updated": False, "no_channel_yet": True, "status": get_ota_status()}
        return {"ok": False, "updated": False, "error": f"HTTP {he.code}", "status": get_ota_status()}
    except Exception as exc:
        return {"ok": False, "updated": False, "error": str(exc), "status": get_ota_status()}

    if not isinstance(manifest, dict):
        return {"ok": False, "updated": False, "error": "Invalid OTA manifest"}

    if not manifest.get("active", True):
        if st.get("applied_patch_id"):
            reset_local_ota_patches()
            return {"ok": True, "updated": True, "revoked": True, "reload_ui": True, "status": get_ota_status()}
        return {"ok": True, "updated": False, "status": get_ota_status()}

    target_base = _base_app_version(manifest.get("target_version") or "")
    if not target_base or target_base != _base_app_version():
        return {"ok": True, "updated": False, "version_mismatch": True, "status": get_ota_status()}

    patch_id = str(manifest.get("patch_id") or "").strip()
    files_spec = manifest.get("files") or {}
    if not patch_id or not isinstance(files_spec, dict) or not files_spec:
        return {"ok": True, "updated": False, "status": get_ota_status()}

    already_have = (st.get("applied_patch_id") == patch_id) and all(
        os.path.isfile(os.path.join(_ota_dir(), fn)) for fn in files_spec if fn in ("index.html", "server.py")
    )
    if already_have:
        return {"ok": True, "updated": False, "already_applied": True, "status": get_ota_status()}

    is_dev_git_repo = (not IS_ANDROID) and os.path.isdir(os.path.join(BASE_DIR, ".git"))

    staged = {}
    for fname, meta in files_spec.items():
        if fname not in ("index.html", "server.py") or not isinstance(meta, dict):
            continue
        exp_sha = str(meta.get("sha256") or "").strip().lower()
        if len(exp_sha) != 64:
            raise RuntimeError(f"Missing valid SHA-256 for {fname}")
        f_url = f"https://raw.githubusercontent.com/{GITHUB_REPO}/{_OTA_BRANCH}/{fname}?p={urllib.parse.quote(patch_id)}"
        f_bytes, _ = ka_fetch_bytes(
            f_url,
            headers={"User-Agent": f"PH-Explorer/{APP_VERSION}", "Accept-Encoding": "gzip, deflate"},
            timeout=25,
            retries=2,
        )
        got_sha = hashlib.sha256(f_bytes).hexdigest().lower()
        if got_sha != exp_sha:
            raise RuntimeError(f"SHA-256 mismatch on {fname} (expected {exp_sha[:10]}, got {got_sha[:10]})")
        if fname == "server.py":
            compile(f_bytes.decode("utf-8"), "ota_server.py", "exec")
        elif fname == "index.html":
            txt_chk = f_bytes.decode("utf-8", "ignore")
            if "</html>" not in txt_chk.lower() or len(f_bytes) < 4096:
                raise RuntimeError("Corrupted OTA index.html payload")
        staged[fname] = f_bytes

    if not staged:
        return {"ok": True, "updated": False, "status": get_ota_status()}

    with _OTA_LOCK:
        odir = _ota_dir()
        for fname, data in staged.items():
            dest = os.path.join(odir, fname)
            tmp = dest + ".tmp"
            with open(tmp, "wb") as out_f:
                out_f.write(data)
            os.replace(tmp, dest)
            if fname == "server.py" and not IS_ANDROID and not is_dev_git_repo:
                root_srv = os.path.join(BASE_DIR, "server.py")
                bak_srv = os.path.join(odir, "server.py.base.bak")
                try:
                    if os.path.isfile(root_srv) and not os.path.isfile(bak_srv):
                        shutil.copy2(root_srv, bak_srv)
                    tmp_r = root_srv + ".ota.tmp"
                    with open(tmp_r, "wb") as rf:
                        rf.write(data)
                    os.replace(tmp_r, root_srv)
                except Exception:
                    pass

        st = _load_ota_state_unlocked()
        st["base_version"] = _base_app_version()
        st["applied_patch_id"] = patch_id
        st["patch_number"] = int(manifest.get("patch_number") or (st.get("patch_number") or 0) + 1)
        st["note"] = str(manifest.get("note") or "").strip()[:200]
        st["applied_at"] = int(time.time())
        st["files"] = sorted(staged.keys())
        st["pending_server_restart"] = "server.py" in staged
        _save_ota_state_unlocked(st)

    with _CACHE_LOCK:
        _INDEX_HTML_CACHE.clear()

    return {
        "ok": True,
        "updated": True,
        "patch_id": patch_id,
        "patch_number": st["patch_number"],
        "note": st["note"],
        "files": st["files"],
        "reload_ui": bool(manifest.get("reload_ui", "index.html" in staged)),
        "pending_server_restart": st["pending_server_restart"],
        "status": get_ota_status(),
    }


def _find_gh_cli_binary():
    candidates = [
        shutil.which("gh"),
        os.path.expandvars(r"%LOCALAPPDATA%\Programs\GitTools\gh\bin\gh.exe"),
        r"C:\Program Files\GitHub CLI\gh.exe",
    ]
    for c in candidates:
        if c and os.path.isfile(c):
            return c
    return ""


def admin_publish_ota_hotpatch(payload):
    """Master-Admin-only 1-click Remote OTA Hot-Patch Publisher: pushes SHA-256 verified files to GitHub 'ota-hotpatch' branch without triggering APK release builds."""
    if IS_ANDROID or not _official_admin_key():
        raise PermissionError("Master Admin key required on local machine to publish remote OTA hot-patches")
    gh_bin = _find_gh_cli_binary()
    if not gh_bin:
        raise RuntimeError("GitHub CLI (gh) not found on this machine")

    opts = payload or {}
    revoke = bool(opts.get("revoke", False))
    note = str(opts.get("note") or "Silent stability & UI hotfix").strip()[:180]
    include_index = bool(opts.get("include_index", True))
    include_server = bool(opts.get("include_server", False))
    target_ver = _base_app_version(opts.get("target_version") or APP_VERSION)

    def _gh_api(method, endpoint, body_obj=None):
        cmd = [gh_bin, "api", "-X", method, endpoint]
        inp = None
        if body_obj is not None:
            cmd += ["--input", "-"]
            inp = json.dumps(body_obj).encode("utf-8")
        proc = subprocess.run(cmd, input=inp, timeout=90, **_quiet_subprocess_kwargs())
        out_s = (proc.stdout or b"").decode("utf-8", "replace").strip()
        err_s = (proc.stderr or b"").decode("utf-8", "replace").strip()
        if proc.returncode != 0:
            raise RuntimeError(f"gh api {method} {endpoint} failed: {err_s or out_s}")
        return json.loads(out_s) if out_s else {}

    try:
        branch_ref = _gh_api("GET", f"repos/{GITHUB_REPO}/git/ref/heads/{_OTA_BRANCH}")
        parent_commit_sha = ((branch_ref.get("object") or {}).get("sha") or "").strip()
    except Exception:
        main_ref = _gh_api("GET", f"repos/{GITHUB_REPO}/git/ref/heads/main")
        parent_commit_sha = ((main_ref.get("object") or {}).get("sha") or "").strip()
        if not parent_commit_sha:
            raise RuntimeError("Could not read main branch SHA from GitHub")
        _gh_api("POST", f"repos/{GITHUB_REPO}/git/refs", {"ref": f"refs/heads/{_OTA_BRANCH}", "sha": parent_commit_sha})

    parent_commit = _gh_api("GET", f"repos/{GITHUB_REPO}/git/commits/{parent_commit_sha}")
    base_tree_sha = ((parent_commit.get("tree") or {}).get("sha") or "").strip()
    if not base_tree_sha:
        raise RuntimeError("Could not read base Git tree SHA for ota-hotpatch branch")

    def _commit_branch_files_atomic(files_dict, commit_msg):
        tree_entries = []
        for repo_path, raw_bytes in files_dict.items():
            blob_res = _gh_api(
                "POST",
                f"repos/{GITHUB_REPO}/git/blobs",
                {"content": base64.b64encode(raw_bytes).decode("ascii"), "encoding": "base64"},
            )
            blob_sha = str(blob_res.get("sha") or "").strip()
            if not blob_sha:
                raise RuntimeError(f"Failed creating Git blob for {repo_path}")
            tree_entries.append({
                "path": repo_path,
                "mode": "100644",
                "type": "blob",
                "sha": blob_sha,
            })
        new_tree = _gh_api(
            "POST",
            f"repos/{GITHUB_REPO}/git/trees",
            {"base_tree": base_tree_sha, "tree": tree_entries},
        )
        new_tree_sha = str(new_tree.get("sha") or "").strip()
        new_commit = _gh_api(
            "POST",
            f"repos/{GITHUB_REPO}/git/commits",
            {"message": commit_msg, "tree": new_tree_sha, "parents": [parent_commit_sha]},
        )
        new_commit_sha = str(new_commit.get("sha") or "").strip()
        return _gh_api(
            "PATCH",
            f"repos/{GITHUB_REPO}/git/refs/heads/{_OTA_BRANCH}",
            {"sha": new_commit_sha, "force": True},
        )

    prev_num = 0
    try:
        prev_m = _gh_api("GET", f"repos/{GITHUB_REPO}/contents/manifest.json?ref={_OTA_BRANCH}")
        if prev_m.get("content"):
            prev_json = json.loads(base64.b64decode(prev_m["content"]).decode("utf-8", "ignore"))
            if _base_app_version(prev_json.get("target_version") or "") == target_ver:
                prev_num = int(prev_json.get("patch_number") or 0)
    except Exception:
        prev_num = 0

    if revoke:
        rev_manifest = {
            "active": False,
            "patch_id": f"{target_ver}-revoked-{int(time.time())}",
            "patch_number": prev_num,
            "target_version": target_ver,
            "note": "Recalled to base build",
            "published_at": int(time.time()),
            "files": {},
        }
        _commit_branch_files_atomic(
            {"manifest.json": json.dumps(rev_manifest, indent=2).encode("utf-8")},
            f"OTA: Recall hotpatch for v{target_ver}",
        )
        reset_local_ota_patches()
        return {"ok": True, "revoked": True, "manifest": rev_manifest}

    if not include_index and not include_server:
        raise ValueError("Select at least index.html or server.py to push in the hot-patch")

    next_num = prev_num + 1
    patch_id = f"{target_ver}-p{next_num}-{int(time.time())}"
    files_manifest = {}
    atomic_files = {}

    if include_index:
        idx_p = os.path.join(BASE_DIR, "index.html")
        idx_b = open(idx_p, "rb").read()
        atomic_files["index.html"] = idx_b
        files_manifest["index.html"] = {"sha256": hashlib.sha256(idx_b).hexdigest().lower(), "size": len(idx_b)}
    if include_server:
        srv_p = os.path.join(BASE_DIR, "server.py")
        srv_b = open(srv_p, "rb").read()
        compile(srv_b.decode("utf-8"), "server.py", "exec")
        atomic_files["server.py"] = srv_b
        files_manifest["server.py"] = {"sha256": hashlib.sha256(srv_b).hexdigest().lower(), "size": len(srv_b)}

    manifest_obj = {
        "active": True,
        "patch_id": patch_id,
        "patch_number": next_num,
        "target_version": target_ver,
        "note": note,
        "reload_ui": include_index,
        "published_at": int(time.time()),
        "files": files_manifest,
    }
    atomic_files["manifest.json"] = json.dumps(manifest_obj, indent=2).encode("utf-8")
    _commit_branch_files_atomic(
        atomic_files,
        f"OTA v{target_ver} Patch #{next_num}: {note}",
    )
    return {"ok": True, "published": True, "manifest": manifest_obj}


def _boot_ota_check():
    time.sleep(4.5)
    try:
        check_and_apply_ota_hotpatch(force=False)
    except Exception:
        pass


# --- LOCAL AI TASTE PERSONALIZATION & "RECOMMENDED FOR YOU" ENGINE ---
_TASTE_LOCK = threading.RLock()
_TASTE_STOPWORDS = {
    "the", "and", "for", "with", "her", "his", "she", "him", "you", "your", "from", "that",
    "this", "gets", "get", "got", "big", "hot", "new", "video", "full", "hd", "1080p", "720p",
    "part", "episode", "vol", "one", "two", "first", "time", "hard", "best", "good", "like",
    "make", "makes", "made", "while", "after", "before", "into", "over", "under", "out", "off",
}


def _taste_profile_path():
    ensure_downloads_dir()
    return os.path.join(DOWNLOADS_DIR, "taste_profile.json")


def _empty_taste_profile(enabled=True, wiped_at=0):
    return {
        "enabled": bool(enabled),
        "updated_at": int(time.time()),
        "wiped_at": int(wiped_at or 0),
        "bootstrapped": False,
        "signal_count": 0,
        "stars": {},
        "uploaders": {},
        "tags": {},
        "categories": {},
        "phrases": {},
        "keywords": {},
        "searches": [],
        "watched_ids": [],
        "watched_meta": {},
        "duration_samples": [],
        "muted_terms": [],
    }


def _load_taste_unlocked():
    p = _taste_profile_path()
    base = _empty_taste_profile(enabled=True, wiped_at=0)
    if os.path.isfile(p):
        try:
            with open(p, "r", encoding="utf-8") as f:
                d = json.load(f)
            if isinstance(d, dict):
                for k in ("enabled", "updated_at", "wiped_at", "bootstrapped", "signal_count"):
                    if k in d:
                        base[k] = d[k]
                for bucket in ("stars", "uploaders", "tags", "categories", "phrases", "keywords", "watched_meta"):
                    if isinstance(d.get(bucket), dict):
                        base[bucket] = d[bucket]
                for arr_k in ("searches", "watched_ids", "duration_samples", "muted_terms"):
                    if isinstance(d.get(arr_k), list):
                        base[arr_k] = d[arr_k]
        except Exception:
            pass
    return base


def _save_taste_unlocked(prof):
    prof["updated_at"] = int(time.time())
    p = _taste_profile_path()
    tmp = p + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(prof, f, ensure_ascii=False, indent=2)
    os.replace(tmp, p)


def _bump_taste_bucket(bucket_dict, raw_key, weight, now_ts, max_items=120, extra_meta=None):
    key = str(raw_key or "").strip()
    if not key or len(key) < 2:
        return
    match_k = next((k for k in bucket_dict if k.lower() == key.lower()), key)
    entry = bucket_dict.get(match_k)
    if not isinstance(entry, dict):
        entry = {"score": 0.0, "ts": now_ts, "hits": 0}
    age_days = max(0.0, (now_ts - float(entry.get("ts") or now_ts)) / 86400.0)
    decayed = float(entry.get("score") or 0.0) * (0.5 ** (age_days / 24.0))
    entry["score"] = round(min(250.0, decayed + float(weight)), 3)
    entry["ts"] = now_ts
    entry["hits"] = int(entry.get("hits") or 0) + 1
    if extra_meta and isinstance(extra_meta, dict):
        for mk, mv in extra_meta.items():
            if mv:
                entry[mk] = mv
    bucket_dict[match_k] = entry
    if len(bucket_dict) > max_items:
        worst_k = min(bucket_dict.keys(), key=lambda k: float((bucket_dict[k] or {}).get("score") or 0.0))
        bucket_dict.pop(worst_k, None)


def _extract_title_keywords(title_str):
    words = re.findall(r"[a-zA-Z]{3,18}", str(title_str or "").lower())
    out = []
    for w in words:
        if len(w) >= 4 and w not in _TASTE_STOPWORDS and w not in out:
            out.append(w)
        if len(out) >= 10:
            break
    return out


def _extract_title_phrases(title_str):
    """Extract meaningful 2-word bigrams from video titles & queries for high-precision topic learning."""
    words = [
        w for w in re.findall(r"[a-zA-Z]{3,18}", str(title_str or "").lower())
        if w not in _TASTE_STOPWORDS
    ]
    phrases = []
    for i in range(len(words) - 1):
        bg = f"{words[i]} {words[i + 1]}"
        if len(bg) >= 8 and bg not in phrases:
            phrases.append(bg)
        if len(phrases) >= 6:
            break
    return phrases


def _ingest_video_into_taste_unlocked(prof, vobj, mult=1.0, now_ts=None, is_high_intent=False):
    if not isinstance(vobj, dict):
        return False
    now_ts = int(now_ts or time.time())
    vid = str(vobj.get("id") or vobj.get("vkey") or "").strip()
    dur_s = int(
        vobj.get("duration_seconds")
        or vobj.get("durationSec")
        or _parse_duration_str_to_sec(vobj.get("duration"))
        or 0
    )
    prog_s = int(vobj.get("progress_sec") or vobj.get("progressSec") or 0)
    comp_ratio = min(1.0, prog_s / dur_s) if (dur_s > 20 and prog_s > 0) else 0.0
    if comp_ratio >= 0.45:
        mult = mult * (1.0 + 0.55 * comp_ratio)

    if vid and not vid.startswith("local-"):
        if vid in prof["watched_ids"]:
            prof["watched_ids"].remove(vid)
        prof["watched_ids"].insert(0, vid)
        del prof["watched_ids"][1000:]
        wmeta = prof.setdefault("watched_meta", {})
        prev_m = wmeta.get(vid) if isinstance(wmeta.get(vid), dict) else {}
        wmeta[vid] = {
            "ratio": round(max(float(prev_m.get("ratio") or 0.0), comp_ratio), 2),
            "plays": int(prev_m.get("plays") or 0) + 1,
            "high": bool(prev_m.get("high") or is_high_intent or comp_ratio >= 0.6),
            "ts": now_ts,
        }
        if len(wmeta) > 1000:
            oldest_vk = min(wmeta.keys(), key=lambda k: int((wmeta[k] or {}).get("ts") or 0))
            wmeta.pop(oldest_vk, None)

    for s in (vobj.get("stars") or [])[:10]:
        _bump_taste_bucket(prof["stars"], s, 3.8 * mult, now_ts, max_items=180)
    upl = str(vobj.get("uploader") or "").strip()
    if upl and upl.lower() not in ("pornhub", "offline library", "creator", "local file"):
        _bump_taste_bucket(
            prof["uploaders"],
            upl,
            2.1 * mult,
            now_ts,
            max_items=140,
            extra_meta={"path": str(vobj.get("uploader_path") or "")},
        )
    for c in (vobj.get("categories") or [])[:10]:
        _bump_taste_bucket(prof["categories"], c, 2.5 * mult, now_ts, max_items=140)
    for t in (vobj.get("tags") or [])[:16]:
        _bump_taste_bucket(prof["tags"], t, 1.9 * mult, now_ts, max_items=240)
    title_txt = vobj.get("title") or ""
    for ph in _extract_title_phrases(title_txt):
        _bump_taste_bucket(prof.setdefault("phrases", {}), ph, 1.55 * mult, now_ts, max_items=180)
    for kw in _extract_title_keywords(title_txt):
        _bump_taste_bucket(prof["keywords"], kw, 1.1 * mult, now_ts, max_items=220)

    if 45 <= dur_s <= 10800:
        prof["duration_samples"].insert(0, dur_s)
        del prof["duration_samples"][160:]

    prof["signal_count"] = int(prof.get("signal_count") or 0) + 1
    return True


def _invalidate_recs_cache():
    with _CACHE_LOCK:
        for ck in list(_CACHE.keys()):
            if str(ck).startswith(("recs_feed:", "recs_shorties:")):
                _CACHE.pop(ck, None)


def record_taste_signal(event_type, payload):
    """Record user taste signal strictly locally when Personalization is enabled."""
    ev = str(event_type or "").strip().lower()
    data = payload if isinstance(payload, dict) else {}
    with _TASTE_LOCK:
        prof = _load_taste_unlocked()
        if not prof.get("enabled", True):
            return {"ok": True, "enabled": False, "recorded": False}
        now_ts = int(time.time())
        changed = False
        if ev in ("watch", "shortie_watch"):
            changed = _ingest_video_into_taste_unlocked(prof, data, mult=(0.75 if ev == "shortie_watch" else 1.0), now_ts=now_ts)
        elif ev in ("favorite", "collection_add", "download", "shortie_like", "queue_add"):
            w_m = 1.35 if ev == "queue_add" else 1.85
            changed = _ingest_video_into_taste_unlocked(prof, data, mult=w_m, now_ts=now_ts, is_high_intent=True)
        elif ev == "engagement":
            ratio = float(data.get("ratio") or 0.0)
            if ratio >= 0.45:
                changed = _ingest_video_into_taste_unlocked(
                    prof,
                    data.get("video") or data,
                    mult=min(1.65, 0.65 + ratio),
                    now_ts=now_ts,
                    is_high_intent=(ratio >= 0.65),
                )
        elif ev == "search":
            q = re.sub(r"\s+", " ", str(data.get("query") or "").strip())
            if len(q) >= 2 and not _extract_viewkey_any(q):
                ql = q.lower()
                prof["searches"] = [x for x in prof["searches"] if x.lower() != ql]
                prof["searches"].insert(0, q[:70])
                del prof["searches"][80:]
                _bump_taste_bucket(prof["tags"], q[:45], 2.9, now_ts, max_items=240)
                for ph in _extract_title_phrases(q):
                    _bump_taste_bucket(prof.setdefault("phrases", {}), ph, 2.2, now_ts, max_items=180)
                for kw in _extract_title_keywords(q):
                    _bump_taste_bucket(prof["keywords"], kw, 1.65, now_ts, max_items=220)
                prof["signal_count"] = int(prof.get("signal_count") or 0) + 1
                changed = True
        elif ev == "performer":
            pname = str(data.get("name") or "").strip()
            if pname and pname.lower() != "pornhub":
                _bump_taste_bucket(
                    prof["stars"],
                    pname,
                    3.5,
                    now_ts,
                    max_items=180,
                    extra_meta={"path": str(data.get("path") or "")},
                )
                prof["signal_count"] = int(prof.get("signal_count") or 0) + 1
                changed = True
        if changed:
            _save_taste_unlocked(prof)
    if changed:
        _invalidate_recs_cache()
    return {"ok": True, "enabled": True, "recorded": changed}


def _enrich_bare_history_items_from_ph(items_list, max_fetch=24):
    """Fetch full pornstars, tags & categories via fast Webmasters JSON for history items that only stored title/uploader."""
    need_vks = []
    seen_vk = set()
    for it in items_list:
        if not isinstance(it, dict):
            continue
        vk = _extract_viewkey_any(it.get("id") or "")
        if not vk or vk in seen_vk:
            continue
        if not (it.get("tags") or it.get("categories") or it.get("stars")):
            seen_vk.add(vk)
            need_vks.append(vk)
        if len(need_vks) >= max_fetch:
            break
    if not need_vks:
        return {}

    def _fetch_wm(vk):
        try:
            wm = http_get_json(
                f"https://www.pornhub.com/webmasters/video_by_id?id={urllib.parse.quote(vk)}",
                timeout=6,
            )
            vobj = (wm or {}).get("video") if isinstance(wm, dict) else None
            if isinstance(vobj, dict):
                return vk, normalize_api_video(vobj)
        except Exception:
            pass
        return vk, None

    enriched = {}
    with ThreadPoolExecutor(max_workers=min(6, len(need_vks))) as pool:
        for vk, norm_v in pool.map(_fetch_wm, need_vks):
            if norm_v:
                enriched[vk] = norm_v
    return enriched


def sync_local_history_to_taste(payload, force_rebuild=False):
    """Harvest ALL local watch history, search history, queue, collections & downloads (with optional deep PH metadata enrichment on rebuild)."""
    data = payload if isinstance(payload, dict) else {}
    watch_list = data.get("watch_history") if isinstance(data.get("watch_history"), list) else []
    search_list = data.get("search_history") if isinstance(data.get("search_history"), list) else []
    queue_list = data.get("play_queue") if isinstance(data.get("play_queue"), list) else []

    enriched_map = {}
    if force_rebuild:
        try:
            cols_tmp = _load_collections_unlocked()
            col_items = [it for c in cols_tmp for it in (c.get("items") or [])]
        except Exception:
            col_items = []
        enriched_map = _enrich_bare_history_items_from_ph(watch_list[:40] + col_items[:20], max_fetch=24)
    else:
        # Even on initial automatic bootstrap, enrich top 10 bare watch history items if not bootstrapped yet
        with _TASTE_LOCK:
            already_boot = bool(_load_taste_unlocked().get("bootstrapped"))
            already_wiped = int(_load_taste_unlocked().get("wiped_at") or 0)
        if not already_boot and not already_wiped and watch_list:
            enriched_map = _enrich_bare_history_items_from_ph(watch_list[:12], max_fetch=10)

    with _TASTE_LOCK:
        old_prof = _load_taste_unlocked()
        if force_rebuild:
            # User explicitly clicked 'Re-Scan & Rebuild Profile' — restore wiped_at=0, preserve muted_terms & enabled=True!
            prof = _empty_taste_profile(enabled=True, wiped_at=0)
            prof["muted_terms"] = list(old_prof.get("muted_terms") or [])
        else:
            prof = old_prof
            if not prof.get("enabled", True):
                return get_taste_profile_status()

        wiped_at_ms = 0 if force_rebuild else (int(prof.get("wiped_at") or 0) * 1000)
        now_ts = int(time.time())
        changed = bool(force_rebuild)

        # 1. Ingest ALL Watch History items (all 200+, weighted by recency & watch completion!)
        for idx, item in enumerate(watch_list[:250]):
            if not isinstance(item, dict):
                continue
            ts_ms = int(item.get("watched_at") or item.get("watchedAt") or item.get("ts") or 0)
            if wiped_at_ms and ts_ms and (ts_ms <= wiped_at_ms):
                continue
            vid = str(item.get("id") or "").strip()
            if not force_rebuild and vid and vid in prof["watched_ids"] and prof.get("bootstrapped"):
                continue
            merged_item = dict(enriched_map.get(vid) or {}, **{k: v for k, v in item.items() if v}) if vid in enriched_map else item
            recency_w = max(0.32, 1.15 - (idx * 0.004))
            _ingest_video_into_taste_unlocked(prof, merged_item, mult=recency_w, now_ts=now_ts)
            changed = True

        # 2. Ingest ALL Search History queries
        if force_rebuild or (not wiped_at_ms and not prof.get("bootstrapped")):
            for idx, sq in enumerate(search_list[:100]):
                q = str((sq.get("query") if isinstance(sq, dict) else sq) or "").strip()
                if len(q) >= 2 and not _extract_viewkey_any(q):
                    if q.lower() not in {x.lower() for x in prof["searches"]}:
                        prof["searches"].append(q[:70])
                    w_q = max(0.75, 2.5 - idx * 0.03)
                    _bump_taste_bucket(prof["tags"], q[:45], w_q, now_ts, max_items=240)
                    for ph in _extract_title_phrases(q):
                        _bump_taste_bucket(prof.setdefault("phrases", {}), ph, 1.9, now_ts, max_items=180)
                    for kw in _extract_title_keywords(q):
                        _bump_taste_bucket(prof["keywords"], kw, 1.25, now_ts, max_items=220)
                    prof["signal_count"] = int(prof.get("signal_count") or 0) + 1
                    changed = True

        # 3. Ingest Up-Next Play Queue items
        if force_rebuild or not prof.get("bootstrapped"):
            for qit in queue_list[:60]:
                if isinstance(qit, dict):
                    _ingest_video_into_taste_unlocked(prof, qit, mult=1.35, now_ts=now_ts, is_high_intent=True)
                    changed = True

        # 4. Ingest ALL Collections (Favorites, Watch Later & Custom Shelves) + ALL Offline Downloads
        if force_rebuild or (not wiped_at_ms and not prof.get("bootstrapped")):
            try:
                for col in _load_collections_unlocked():
                    w_mult = 1.95 if col.get("id") == "favorites" else 1.45
                    for it in (col.get("items") or [])[:200]:
                        vid = str(it.get("id") or "").strip()
                        merged_it = dict(enriched_map.get(vid) or {}, **{k: v for k, v in it.items() if v}) if vid in enriched_map else it
                        _ingest_video_into_taste_unlocked(prof, merged_it, mult=w_mult, now_ts=now_ts, is_high_intent=True)
                        changed = True
            except Exception:
                pass
            try:
                for dl in load_downloads_index()[:250]:
                    if force_rebuild or int((dl.get("completed_at") or 0) * 1000) > wiped_at_ms:
                        _ingest_video_into_taste_unlocked(prof, dl, mult=1.8, now_ts=now_ts, is_high_intent=True)
                        changed = True
            except Exception:
                pass

        if not prof.get("bootstrapped"):
            prof["bootstrapped"] = True
            changed = True
        if changed:
            _save_taste_unlocked(prof)
    if changed:
        _invalidate_recs_cache()
    return get_taste_profile_status()


def _ranked_bucket_items(bucket_dict, muted_lower, limit=12):
    now_ts = time.time()
    scored = []
    for k, meta in (bucket_dict or {}).items():
        if not isinstance(meta, dict) or k.lower() in muted_lower:
            continue
        age_days = max(0.0, (now_ts - float(meta.get("ts") or now_ts)) / 86400.0)
        eff = float(meta.get("score") or 0.0) * (0.5 ** (age_days / 24.0))
        if eff >= 0.25:
            scored.append((eff, k, meta))
    scored.sort(key=lambda x: x[0], reverse=True)
    return [{"name": k, "score": round(sc, 2), "hits": int(m.get("hits") or 1), "path": m.get("path") or ""} for sc, k, m in scored[:limit]]


def get_taste_profile_status():
    with _TASTE_LOCK:
        prof = _load_taste_unlocked()
    muted_lower = {str(x).lower() for x in (prof.get("muted_terms") or [])}
    top_stars = _ranked_bucket_items(prof.get("stars"), muted_lower, 16)
    top_cats = _ranked_bucket_items(prof.get("categories"), muted_lower, 16)
    top_tags = _ranked_bucket_items(prof.get("tags"), muted_lower, 20)
    top_uploaders = _ranked_bucket_items(prof.get("uploaders"), muted_lower, 14)
    top_phrases = _ranked_bucket_items(prof.get("phrases"), muted_lower, 16)
    top_keywords = _ranked_bucket_items(prof.get("keywords"), muted_lower, 18)
    durs = prof.get("duration_samples") or []
    avg_dur = int(sum(durs) / len(durs)) if durs else 0
    total_points = (
        len(prof.get("stars") or {})
        + len(prof.get("categories") or {})
        + len(prof.get("tags") or {})
        + len(prof.get("uploaders") or {})
        + len(prof.get("phrases") or {})
        + len(prof.get("keywords") or {})
        + len(prof.get("searches") or [])
    )
    has_data = bool(top_stars or top_cats or top_tags or top_uploaders or top_phrases or top_keywords or (prof.get("searches") or []))
    return {
        "ok": True,
        "enabled": bool(prof.get("enabled", True)),
        "has_data": has_data,
        "signal_count": int(prof.get("signal_count") or 0),
        "total_data_points": total_points,
        "watched_count": len(prof.get("watched_ids") or []),
        "wiped_at": int(prof.get("wiped_at") or 0),
        "avg_duration_sec": avg_dur,
        "muted_terms": list(prof.get("muted_terms") or []),
        "top_stars": top_stars,
        "top_categories": top_cats,
        "top_tags": top_tags,
        "top_uploaders": top_uploaders,
        "top_phrases": top_phrases,
        "top_keywords": top_keywords,
        "recent_searches": list((prof.get("searches") or [])[:16]),
    }


def get_full_taste_data():
    """Return every single collected data point across all buckets for the user's Data Inspector & Editor."""
    with _TASTE_LOCK:
        prof = _load_taste_unlocked()
    empty_set = set()
    durs = prof.get("duration_samples") or []
    avg_dur = int(sum(durs) / len(durs)) if durs else 0
    return {
        "ok": True,
        "enabled": bool(prof.get("enabled", True)),
        "signal_count": int(prof.get("signal_count") or 0),
        "watched_count": len(prof.get("watched_ids") or []),
        "avg_duration_sec": avg_dur,
        "stars": _ranked_bucket_items(prof.get("stars"), empty_set, 200),
        "categories": _ranked_bucket_items(prof.get("categories"), empty_set, 200),
        "tags": _ranked_bucket_items(prof.get("tags"), empty_set, 250),
        "uploaders": _ranked_bucket_items(prof.get("uploaders"), empty_set, 160),
        "phrases": _ranked_bucket_items(prof.get("phrases"), empty_set, 200),
        "keywords": _ranked_bucket_items(prof.get("keywords"), empty_set, 240),
        "searches": list(prof.get("searches") or []),
        "muted_terms": list(prof.get("muted_terms") or []),
    }


def edit_taste_profile_data(payload):
    """Allow the user to directly inspect, add, re-weight, or delete any collected taste item."""
    data = payload if isinstance(payload, dict) else {}
    action = str(data.get("action") or "").strip().lower()
    bucket_name = str(data.get("bucket") or "").strip().lower()
    name = str(data.get("name") or data.get("term") or "").strip()[:70]
    valid_buckets = {"stars", "categories", "tags", "uploaders", "phrases", "keywords"}

    with _TASTE_LOCK:
        prof = _load_taste_unlocked()
        now_ts = int(time.time())
        if action == "upsert" and bucket_name in valid_buckets and name:
            score_val = max(0.3, min(250.0, float(data.get("score") or 12.0)))
            bdict = prof.setdefault(bucket_name, {})
            match_k = next((k for k in bdict if k.lower() == name.lower()), name)
            prev_e = bdict.get(match_k) if isinstance(bdict.get(match_k), dict) else {}
            bdict[match_k] = {
                "score": round(score_val, 2),
                "ts": now_ts,
                "hits": max(1, int(prev_e.get("hits") or 1)),
                "path": str(prev_e.get("path") or ""),
            }
            prof["signal_count"] = max(1, int(prof.get("signal_count") or 0) + 1)
            _save_taste_unlocked(prof)
        elif action == "delete" and name:
            if bucket_name in valid_buckets:
                bdict = prof.get(bucket_name) or {}
                for k in [k for k in list(bdict.keys()) if k.lower() == name.lower()]:
                    bdict.pop(k, None)
                _save_taste_unlocked(prof)
            elif bucket_name == "searches":
                prof["searches"] = [s for s in (prof.get("searches") or []) if s.lower() != name.lower()]
                _save_taste_unlocked(prof)
            elif bucket_name == "muted_terms":
                prof["muted_terms"] = [s for s in (prof.get("muted_terms") or []) if s.lower() != name.lower()]
                _save_taste_unlocked(prof)
        elif action == "set_duration":
            mins = max(0, min(180, int(float(data.get("minutes") or 0))))
            prof["duration_samples"] = [mins * 60] * 6 if mins > 0 else []
            _save_taste_unlocked(prof)
        elif action == "mute" and name:
            cur_m = list(prof.get("muted_terms") or [])
            if not any(x.lower() == name.lower() for x in cur_m):
                cur_m.insert(0, name[:50])
                prof["muted_terms"] = cur_m[:80]
                _save_taste_unlocked(prof)
        elif action == "unmute" and name:
            prof["muted_terms"] = [s for s in (prof.get("muted_terms") or []) if s.lower() != name.lower()]
            _save_taste_unlocked(prof)

    _invalidate_recs_cache()
    return get_full_taste_data()


def set_personalization_enabled(enabled):
    with _TASTE_LOCK:
        prof = _load_taste_unlocked()
        prof["enabled"] = bool(enabled)
        _save_taste_unlocked(prof)
    with _CACHE_LOCK:
        for ck in list(_CACHE.keys()):
            if str(ck).startswith("recs_feed:"):
                _CACHE.pop(ck, None)
    return get_taste_profile_status()


def clear_recommendation_data():
    """Completely erase everything PH-Explorer's taste profile learned about the user."""
    with _TASTE_LOCK:
        old = _load_taste_unlocked()
        fresh = _empty_taste_profile(enabled=bool(old.get("enabled", True)), wiped_at=int(time.time()))
        fresh["bootstrapped"] = True
        _save_taste_unlocked(fresh)
    with _CACHE_LOCK:
        for ck in list(_CACHE.keys()):
            if str(ck).startswith("recs_feed:"):
                _CACHE.pop(ck, None)
    return get_taste_profile_status()


def toggle_muted_taste_term(term):
    t = str(term or "").strip()
    if not t:
        return get_taste_profile_status()
    with _TASTE_LOCK:
        prof = _load_taste_unlocked()
        cur = list(prof.get("muted_terms") or [])
        hit = next((x for x in cur if x.lower() == t.lower()), None)
        if hit:
            cur.remove(hit)
        else:
            cur.append(t[:50])
        prof["muted_terms"] = cur[:60]
        _save_taste_unlocked(prof)
    with _CACHE_LOCK:
        for ck in list(_CACHE.keys()):
            if str(ck).startswith("recs_feed:"):
                _CACHE.pop(ck, None)
    return get_taste_profile_status()


def get_personalized_recommendations(page=1, force_refresh=False):
    """Synthesize a personalized 'Recommended For You' video feed using 6-stream candidate retrieval + co-watch graph + multi-factor affinity scoring."""
    page = max(1, _safe_int(page, 1, 1))
    status = get_taste_profile_status()
    if not status["enabled"]:
        return {
            "ok": True,
            "enabled": False,
            "has_data": False,
            "page": page,
            "videos": [],
            "profile": status,
        }
    if not status["has_data"]:
        return {
            "ok": True,
            "enabled": True,
            "has_data": False,
            "page": page,
            "videos": [],
            "profile": status,
        }

    cache_key = f"recs_feed:{page}:{status['signal_count']}:{status['total_data_points']}:{len(status['muted_terms'])}"
    if not force_refresh:
        cached = cache_get(cache_key, ttl=360)
        if cached:
            return cached

    with _TASTE_LOCK:
        prof = _load_taste_unlocked()
    watched_set = set(prof.get("watched_ids") or [])
    wmeta_map = prof.get("watched_meta") or {}
    muted_lower = {str(x).lower() for x in (prof.get("muted_terms") or [])}

    stars = status["top_stars"]
    cats = status["top_categories"]
    tags = status["top_tags"]
    uploaders = status["top_uploaders"]
    phrases = status.get("top_phrases") or []
    keywords = status["top_keywords"]
    searches = [s for s in status["recent_searches"] if s.lower() not in muted_lower]

    query_specs = []
    offset = (page - 1) * 2
    if stars:
        s1 = stars[offset % len(stars)]["name"]
        query_specs.append(("search", s1, "mostviewed" if page % 2 == 0 else "relevant", ((page - 1) // max(1, len(stars))) + 1, f"Performer: {s1}"))
        if len(stars) >= 2:
            s2 = stars[(offset + 1) % len(stars)]["name"]
            if s2.lower() != s1.lower():
                query_specs.append(("search", s2, "rating" if page % 2 == 0 else "newest", 1, f"Performer: {s2}"))

    if tags and cats:
        t1 = tags[offset % len(tags)]["name"]
        c1 = cats[offset % len(cats)]["name"]
        combo = t1 if t1.lower() == c1.lower() else f"{t1} {c1}"
        query_specs.append(("search", combo, "relevant", page, f"{t1} · {c1}"))
    elif tags:
        t1 = tags[offset % len(tags)]["name"]
        query_specs.append(("search", t1, "relevant", page, f"Tag: {t1}"))
    elif cats:
        c1 = cats[offset % len(cats)]["name"]
        query_specs.append(("search", c1, "relevant", page, f"Category: {c1}"))

    if phrases:
        ph1 = phrases[(page - 1) % len(phrases)]["name"]
        if ph1.lower() not in {q[1].lower() for q in query_specs}:
            query_specs.append(("search", ph1, "relevant", page, f"Topic: {ph1}"))

    if searches:
        sq = searches[(page - 1) % len(searches)]
        if sq.lower() not in {q[1].lower() for q in query_specs}:
            query_specs.append(("search", sq, "relevant", page, f"Search: {sq}"))

    if uploaders:
        u1 = uploaders[(page - 1) % len(uploaders)]["name"]
        if u1.lower() not in {q[1].lower() for q in query_specs}:
            query_specs.append(("search", u1, "mostviewed", 1, f"Channel: {u1}"))

    # Co-watch graph stream: pull Pornhub's own related & recommended videos from user's highest-engagement seed video!
    high_seeds = [
        vk for vk in (prof.get("watched_ids") or [])
        if (wmeta_map.get(vk) or {}).get("high") or float((wmeta_map.get(vk) or {}).get("ratio") or 0) >= 0.45
    ] or list(prof.get("watched_ids") or [])
    if high_seeds:
        seed_vk = high_seeds[(page - 1) % len(high_seeds)]
        query_specs.append(("cowatch", seed_vk, "", 1, "Similar to Watched"))

    if not query_specs and keywords:
        kw_q = " ".join(x["name"] for x in keywords[:2])
        query_specs.append(("search", kw_q, "relevant", page, f"Topics: {kw_q}"))

    query_specs = query_specs[:6]

    def _norm_map(items_list):
        if not items_list:
            return {}
        top_sc = max(0.01, float(items_list[0]["score"]))
        return {it["name"].lower(): float(it["score"]) / top_sc for it in items_list}

    star_w = _norm_map(stars)
    cat_w = _norm_map(cats)
    tag_w = _norm_map(tags)
    upl_w = _norm_map(uploaders)
    ph_w = _norm_map(phrases)
    kw_w = _norm_map(keywords)
    pref_dur = status["avg_duration_sec"]

    def _run_cand_query(spec):
        kind, q_txt, ord_by, spg, r_lbl = spec
        try:
            if kind == "cowatch":
                ck_w = f"watch:{q_txt}:0"
                w = cache_get(ck_w, ttl=900)
                if not w:
                    html_w = http_get_text(f"https://www.pornhub.com/view_video.php?viewkey={urllib.parse.quote(q_txt)}", timeout=9)
                    rel_ul = _extract_balanced_ul_by_id(html_w, "relatedVideosCenter") or _extract_balanced_ul_by_id(html_w, "recommendedListings") or html_w
                    items_raw = extract_listing_items_from_ul(rel_ul)
                    vids_cw = [normalize_api_video({}, listing_hint=it) for it in items_raw[:22]]
                    return r_lbl, vids_cw
                vids_cw = list(w.get("related_videos") or []) + list(w.get("recommended_videos") or [])
                return r_lbl, vids_cw[:22]
            res = search_videos(query=q_txt, ordering=ord_by, page=spg, _skip_taste=True)
            return r_lbl, (res.get("videos") or [])[:20]
        except Exception:
            return r_lbl, []

    candidates_by_id = {}
    source_reason_by_id = {}
    with ThreadPoolExecutor(max_workers=min(6, max(1, len(query_specs)))) as pool:
        for r_lbl, vids in pool.map(_run_cand_query, query_specs):
            for idx_pos, v in enumerate(vids):
                vid = str(v.get("id") or "").strip()
                if not vid:
                    continue
                title_low = str(v.get("title") or "").lower()
                v_terms_low = (
                    {s.lower() for s in (v.get("stars") or [])}
                    | {t.lower() for t in (v.get("tags") or [])}
                    | {c.lower() for c in (v.get("categories") or [])}
                )
                if any((mt in title_low or mt in v_terms_low) for mt in muted_lower):
                    continue
                if vid not in candidates_by_id:
                    candidates_by_id[vid] = (v, idx_pos)
                    source_reason_by_id[vid] = r_lbl

    scored_videos = []
    for vid, (v, rank_idx) in candidates_by_id.items():
        score = max(0.15, 1.25 - (rank_idx * 0.035))
        reasons = []
        title_str = v.get("title") or ""
        title_low = title_str.lower()

        for s in v.get("stars") or []:
            sw = star_w.get(s.lower(), 0.0)
            if sw > 0:
                score += 3.6 * sw
                reasons.append(s)
        # Also detect top stars mentioned in video title when listing card didn't populate stars array
        for st_name, sw in list(star_w.items())[:12]:
            if len(st_name) >= 4 and st_name in title_low and not any(r.lower() == st_name for r in reasons):
                score += 2.6 * sw
                reasons.append(next((x["name"] for x in stars if x["name"].lower() == st_name), st_name))

        upl = str(v.get("uploader") or "").strip()
        if upl and upl_w.get(upl.lower(), 0.0) > 0:
            score += 2.2 * upl_w[upl.lower()]
            if upl not in reasons:
                reasons.append(upl)
        for c in v.get("categories") or []:
            cw = cat_w.get(c.lower(), 0.0)
            if cw > 0:
                score += 2.0 * cw
                if len(reasons) < 3 and c not in reasons:
                    reasons.append(c)
        for t in v.get("tags") or []:
            tw = tag_w.get(t.lower(), 0.0)
            if tw > 0:
                score += 1.75 * tw
                if len(reasons) < 3 and t not in reasons:
                    reasons.append(t)
        for ph in _extract_title_phrases(title_str):
            pw = ph_w.get(ph, 0.0)
            if pw > 0:
                score += 1.55 * pw
                if len(reasons) < 2 and ph not in reasons:
                    reasons.append(ph)
        for kw in _extract_title_keywords(title_str):
            kww = kw_w.get(kw, 0.0)
            if kww > 0:
                score += 1.0 * kww

        vdur = int(v.get("duration_seconds") or 0)
        if pref_dur > 60 and vdur > 30:
            ratio_d = min(pref_dur, vdur) / max(pref_dur, vdur)
            score += 0.8 * ratio_d

        rpct = float(v.get("rating_percent") or 0.0)
        if rpct >= 75:
            score += ((rpct - 70.0) / 30.0) * 0.55

        # Soft freshness nudge instead of discarding watched data: fresh discoveries float up while elite favorites still qualify
        if vid in watched_set:
            wm_e = wmeta_map.get(vid) or {}
            if float(wm_e.get("ratio") or 0.0) >= 0.7:
                score -= 2.1
            else:
                score -= 0.9

        if not reasons and source_reason_by_id.get(vid):
            reasons.append(source_reason_by_id.get(vid))

        v_copy = dict(v)
        v_copy["_rec_score"] = round(score, 3)
        v_copy["match_reasons"] = reasons[:2]
        scored_videos.append(v_copy)

    scored_videos.sort(key=lambda x: x["_rec_score"], reverse=True)
    final_list = scored_videos[:36]
    out = {
        "ok": True,
        "enabled": True,
        "has_data": True,
        "page": page,
        "count": len(final_list),
        "queries_used": [q[4] for q in query_specs],
        "videos": final_list,
        "profile": status,
    }
    cache_set(cache_key, out)
    return out


def get_personalized_shorties(seen_ids=None, count=14, pref_q=0):
    """Fetch multiple Shorties pools & rank them against the user's complete taste profile so both the For You Shorties shelf and continuous Shorties scrolling match user tastes."""
    seen = set(x.strip() for x in (seen_ids or []) if x and x.strip())
    status = get_taste_profile_status()
    if not status["enabled"]:
        return {"ok": True, "enabled": False, "items": [], "count": 0}

    # Pull 2 generous Shorties pools (~22-28 unique Shorties) and score every single item against taste profile
    pool_a = get_shorties_feed(seen_ids=list(seen), count=16, pref_q=pref_q).get("items") or []
    seen_more = set(seen) | {x["id"] for x in pool_a if x.get("id")}
    pool_b = []
    if len(pool_a) < max(10, int(count or 14)):
        try:
            pool_b = get_shorties_feed(seen_ids=list(seen_more), count=14, pref_q=pref_q).get("items") or []
        except Exception:
            pool_b = []

    combined = []
    seen_local = set(seen)
    for it in pool_a + pool_b:
        sid = str(it.get("id") or "").strip()
        if sid and sid not in seen_local:
            seen_local.add(sid)
            combined.append(it)

    if not status["has_data"] or not combined:
        trimmed = combined[: max(6, min(24, int(count or 14)))]
        return {"ok": True, "enabled": True, "personalized": False, "items": trimmed, "count": len(trimmed)}

    muted_lower = {str(x).lower() for x in (status.get("muted_terms") or [])}

    def _wmap(lst):
        if not lst:
            return {}
        top_v = max(0.01, float(lst[0]["score"]))
        return {x["name"].lower(): float(x["score"]) / top_v for x in lst}

    star_w = _wmap(status["top_stars"])
    upl_w = _wmap(status["top_uploaders"])
    cat_w = _wmap(status["top_categories"])
    tag_w = _wmap(status["top_tags"])
    ph_w = _wmap(status.get("top_phrases") or [])
    kw_w = _wmap(status["top_keywords"])

    scored = []
    for idx_s, it in enumerate(combined):
        t_str = str(it.get("title") or "")
        t_low = t_str.lower()
        u_low = str(it.get("uploader") or "").lower()
        if any((m in t_low or m == u_low) for m in muted_lower):
            continue
        sc = 0.5 - (idx_s * 0.01)
        if u_low in upl_w:
            sc += 3.0 * upl_w[u_low]
        if u_low in star_w:
            sc += 3.4 * star_w[u_low]
        for st_k, wv in star_w.items():
            if len(st_k) >= 4 and st_k in t_low:
                sc += 3.2 * wv
        for ct_k, wv in cat_w.items():
            if len(ct_k) >= 3 and ct_k in t_low:
                sc += 1.9 * wv
        for tg_k, wv in tag_w.items():
            if len(tg_k) >= 3 and tg_k in t_low:
                sc += 1.7 * wv
        for ph_k, wv in ph_w.items():
            if ph_k in t_low:
                sc += 1.8 * wv
        for kw in _extract_title_keywords(t_str):
            if kw in kw_w:
                sc += 1.15 * kw_w[kw]
        if it.get("uploader_verified"):
            sc += 0.25
        if it.get("is_hd"):
            sc += 0.15
        it_copy = dict(it)
        it_copy["_rec_score"] = round(sc, 3)
        scored.append(it_copy)

    scored.sort(key=lambda x: x["_rec_score"], reverse=True)
    out_items = scored[: max(6, min(24, int(count or 14)))]
    return {
        "ok": True,
        "enabled": True,
        "personalized": True,
        "items": out_items,
        "count": len(out_items),
    }


# --- DISK-BACKED CUSTOM UI THEMES STORE (Downloads/ui_themes.json) ---
_THEMES_LOCK = threading.RLock()


def _ui_themes_path():
    ensure_downloads_dir()
    return os.path.join(DOWNLOADS_DIR, "ui_themes.json")


def _sanitize_style_dict(raw_d):
    if not isinstance(raw_d, dict):
        return {}
    clean = {}
    for k, v in list(raw_d.items())[:30]:
        ks = re.sub(r"[^a-zA-Z0-9_-]", "", str(k or ""))[:40]
        vs = str(v if v is not None else "").strip()[:120]
        if ks and ";" not in vs and "{" not in vs and "}" not in vs and "<" not in vs:
            clean[ks] = vs
    return clean


def _sanitize_selector_str(raw_sel):
    s = str(raw_sel or "").strip()[:140]
    if not s or any(ch in s for ch in ("{", "}", ";", "<", ">", "@", "\\")):
        return ""
    return s


def _sanitize_overrides_map(raw_ov):
    if not isinstance(raw_ov, dict):
        return {}
    out = {}
    for sel, props in list(raw_ov.items())[:150]:
        cs = _sanitize_selector_str(sel)
        cp = _sanitize_style_dict(props)
        if cs and cp:
            out[cs] = cp
    return out


def _sanitize_groups_list(raw_grps):
    if not isinstance(raw_grps, list):
        return []
    out = []
    for g in raw_grps[:50]:
        if not isinstance(g, dict) or not g.get("name"):
            continue
        gid = re.sub(r"[^a-zA-Z0-9_-]", "", str(g.get("id") or f"grp_{uuid.uuid4().hex[:6]}"))[:40]
        gname = str(g.get("name") or "UI Group").strip()[:44]
        sels = []
        for rs in (g.get("selectors") or [])[:120]:
            cs = _sanitize_selector_str(rs)
            if cs and cs not in sels:
                sels.append(cs)
        out.append({
            "id": gid,
            "name": gname,
            "selectors": sels,
            "styles": _sanitize_style_dict(g.get("styles") or {}),
        })
    return out


def get_saved_ui_themes():
    p = _ui_themes_path()
    with _THEMES_LOCK:
        if os.path.isfile(p):
            try:
                with open(p, "r", encoding="utf-8") as f:
                    d = json.load(f)
                if isinstance(d, dict):
                    return {
                        "ok": True,
                        "active_id": str(d.get("active_id") or "carbon-default"),
                        "active_tokens": d.get("active_tokens") if isinstance(d.get("active_tokens"), dict) else {},
                        "element_overrides": d.get("element_overrides") if isinstance(d.get("element_overrides"), dict) else {},
                        "ui_groups": d.get("ui_groups") if isinstance(d.get("ui_groups"), list) else [],
                        "custom_themes": d.get("custom_themes") if isinstance(d.get("custom_themes"), list) else [],
                    }
            except Exception:
                pass
    return {
        "ok": True,
        "active_id": "carbon-default",
        "active_tokens": {},
        "element_overrides": {},
        "ui_groups": [],
        "custom_themes": [],
    }


def save_ui_themes_payload(payload):
    data = payload if isinstance(payload, dict) else {}
    cur = get_saved_ui_themes()
    if "active_id" in data:
        cur["active_id"] = str(data.get("active_id") or "carbon-default")[:64]
    if isinstance(data.get("active_tokens"), dict):
        cur["active_tokens"] = _sanitize_style_dict(data["active_tokens"]) if len(data["active_tokens"]) <= 30 else {
            re.sub(r"[^a-zA-Z0-9_-]", "", str(k or ""))[:48]: str(v or "").strip()[:120]
            for k, v in list(data["active_tokens"].items())[:80]
            if k and ";" not in str(v) and "{" not in str(v) and "}" not in str(v)
        }
    if "element_overrides" in data:
        cur["element_overrides"] = _sanitize_overrides_map(data.get("element_overrides"))
    if "ui_groups" in data:
        cur["ui_groups"] = _sanitize_groups_list(data.get("ui_groups"))
    if isinstance(data.get("custom_themes"), list):
        clean_list = []
        for item in data["custom_themes"][:40]:
            if not isinstance(item, dict) or not item.get("name"):
                continue
            toks = {
                re.sub(r"[^a-zA-Z0-9_-]", "", str(k or ""))[:48]: str(v or "").strip()[:120]
                for k, v in list((item.get("tokens") or {}).items())[:80]
                if k and ";" not in str(v) and "{" not in str(v) and "}" not in str(v)
            }
            clean_list.append({
                "id": re.sub(r"[^a-zA-Z0-9_-]", "", str(item.get("id") or f"th_{uuid.uuid4().hex[:8]}"))[:48],
                "name": str(item.get("name") or "Custom Theme").strip()[:48],
                "tokens": toks,
                "element_overrides": _sanitize_overrides_map(item.get("element_overrides")),
                "ui_groups": _sanitize_groups_list(item.get("ui_groups")),
                "updated_at": int(item.get("updated_at") or time.time()),
            })
        cur["custom_themes"] = clean_list

    with _THEMES_LOCK:
        p = _ui_themes_path()
        tmp = p + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(
                {
                    "active_id": cur["active_id"],
                    "active_tokens": cur["active_tokens"],
                    "element_overrides": cur["element_overrides"],
                    "ui_groups": cur["ui_groups"],
                    "custom_themes": cur["custom_themes"],
                },
                f,
                ensure_ascii=False,
                indent=2,
            )
        os.replace(tmp, p)
    return cur


# ============================================================================
# FOLLOWED PERFORMERS & CHANNELS (ZERO-ACCOUNT LOCAL SUBSCRIPTIONS)
# & 1-CLICK FULL BACKUP / RESTORE (.phebackup)
# ============================================================================
_SUBS_LOCK = threading.RLock()


def _subscriptions_path():
    ensure_downloads_dir()
    return os.path.join(DOWNLOADS_DIR, "subscriptions.json")


def _load_subscriptions_unlocked():
    p = _subscriptions_path()
    if os.path.isfile(p):
        try:
            with open(p, "r", encoding="utf-8") as f:
                raw = json.load(f)
            if isinstance(raw, list):
                return [x for x in raw if isinstance(x, dict) and (x.get("name") or x.get("path"))]
        except Exception:
            pass
    return []


def _save_subscriptions_unlocked(items):
    p = _subscriptions_path()
    tmp = p + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(items, f, ensure_ascii=False, indent=2)
    os.replace(tmp, p)


def _creator_match_key(name="", path=""):
    clean_p = sanitize_profile_path(path).strip("/").lower() if path else ""
    clean_n = re.sub(r"\s+", " ", str(name or "").strip()).lower()
    return clean_p, clean_n


def list_followed_creators():
    with _SUBS_LOCK:
        items = _load_subscriptions_unlocked()
    return {"ok": True, "creators": items, "count": len(items)}


def toggle_follow_creator(payload):
    data = payload if isinstance(payload, dict) else {}
    raw_in_name = str(data.get("name") or "").strip()
    raw_path = sanitize_profile_path(str(data.get("path") or "")) if data.get("path") else ""
    # If the user pasted a Pornhub performer/channel URL or path into Quick-Add, extract clean path & name
    if not raw_path and raw_in_name and ("://" in raw_in_name or raw_in_name.startswith("/") or "pornhub.com/" in raw_in_name.lower()):
        cand = raw_in_name
        if "pornhub.com/" in cand.lower():
            cand = "/" + cand.split("pornhub.com/", 1)[1].lstrip("/")
        extracted_p = sanitize_profile_path(cand.split("?", 1)[0].split("#", 1)[0])
        if extracted_p:
            raw_path = extracted_p
            raw_in_name = ""
    raw_name = raw_in_name[:80]
    if not raw_name and not raw_path:
        raise ValueError("Missing performer or channel name")
    if not raw_name and raw_path:
        slug_tail = urllib.parse.unquote(raw_path.strip("/").split("/")[-1])
        raw_name = re.sub(r"[-_]+", " ", slug_tail).strip().title()[:80]

    p_key, n_key = _creator_match_key(raw_name, raw_path)
    followed = False
    target_rec = None

    with _SUBS_LOCK:
        items = _load_subscriptions_unlocked()
        keep = []
        removed = False
        for it in items:
            ip, iname = _creator_match_key(it.get("name") or "", it.get("path") or "")
            if (p_key and ip and p_key == ip) or (n_key and iname and n_key == iname):
                removed = True
                continue
            keep.append(it)
        if removed:
            _save_subscriptions_unlocked(keep)
            followed = False
        else:
            target_rec = {
                "id": f"sub_{uuid.uuid4().hex[:8]}",
                "name": raw_name,
                "path": raw_path,
                "kind": str(data.get("kind") or ("Channel" if "/channels/" in raw_path else "Performer")).strip()[:32],
                "avatar": str(data.get("avatar") or "").strip(),
                "verified": bool(data.get("verified", False)),
                "badge": str(data.get("badge") or data.get("badge_title") or "").strip()[:60],
                "followed_at": int(time.time()),
            }
            keep.insert(0, target_rec)
            _save_subscriptions_unlocked(keep)
            followed = True
        final_list = list(keep)

    with _CACHE_LOCK:
        for ck in list(_CACHE.keys()):
            if str(ck).startswith("following_feed:"):
                _CACHE.pop(ck, None)

    if followed and target_rec:
        try:
            record_taste_signal("performer", {"name": target_rec["name"], "path": target_rec["path"]})
        except Exception:
            pass

    return {"ok": True, "followed": followed, "creator": target_rec, "creators": final_list, "count": len(final_list)}


def _parse_relative_age_seconds(added_str):
    s = str(added_str or "").strip().lower()
    if not s:
        return 10**9
    if "just now" in s or "moment" in s:
        return 10
    if "yesterday" in s:
        return 86400
    m = re.search(r"(\d+)\s*(sec|min|hour|hr|day|week|wk|month|mo|year|yr)", s)
    if m:
        n = int(m.group(1))
        u = m.group(2)
        mults = {
            "sec": 1,
            "min": 60,
            "hour": 3600,
            "hr": 3600,
            "day": 86400,
            "week": 604800,
            "wk": 604800,
            "month": 2592000,
            "mo": 2592000,
            "year": 31536000,
            "yr": 31536000,
        }
        for prefix, mult in mults.items():
            if u.startswith(prefix):
                return n * mult
    return 5 * 10**8


def get_following_feed(creator_filter="", sort="newest", page=1, force_refresh=False):
    """Aggregate newest uploads across all followed Performers & Channels (zero Pornhub account required)."""
    page = max(1, _safe_int(page, 1, 1))
    sort = sort if sort in ("newest", "mostviewed", "rating", "longest") else "newest"
    with _SUBS_LOCK:
        creators = _load_subscriptions_unlocked()

    if not creators:
        return {"ok": True, "creators": [], "videos": [], "page": page, "count": 0}

    cf = str(creator_filter or "").strip()
    target_creators = creators
    if cf and cf.lower() != "all":
        cf_p, cf_n = _creator_match_key(cf, cf if cf.startswith("/") else "")
        matched = [
            c for c in creators
            if (cf_p and _creator_match_key(c.get("name"), c.get("path"))[0] == cf_p)
            or (cf_n and _creator_match_key(c.get("name"), c.get("path"))[1] == cf_n)
            or c.get("id") == cf
        ]
        if matched:
            target_creators = matched

    # Rotate window if user follows >12 creators so feed stays fast & covers everyone cleanly
    batch_size = 10
    if len(target_creators) > batch_size:
        start_off = ((page - 1) * batch_size) % len(target_creators)
        rotated = (target_creators[start_off:] + target_creators[:start_off])[:batch_size]
        upstream_page = ((page - 1) // max(1, math.ceil(len(target_creators) / batch_size))) + 1
    else:
        rotated = target_creators
        upstream_page = page

    sig_key = "|".join(f"{c.get('name')}:{c.get('path')}" for c in rotated)
    cache_k = f"following_feed:{cf or 'all'}:{sort}:{page}:{hashlib.md5(sig_key.encode('utf-8', 'ignore')).hexdigest()[:10]}"
    if not force_refresh:
        cached = cache_get(cache_k, ttl=300)
        if cached:
            return {**cached, "creators": creators}

    avatar_updates = {}

    def _fetch_creator(c_obj):
        try:
            res = get_performer_profile(
                path=c_obj.get("path") or "",
                name=c_obj.get("name") or "",
                sort=sort,
                page=upstream_page,
            )
            if res.get("avatar") and (not c_obj.get("avatar") or not c_obj.get("path")):
                avatar_updates[c_obj.get("id") or c_obj.get("name")] = {
                    "avatar": res.get("avatar") or c_obj.get("avatar") or "",
                    "path": res.get("path") or c_obj.get("path") or "",
                    "kind": res.get("kind") or c_obj.get("kind") or "Performer",
                    "verified": bool(res.get("verified", c_obj.get("verified", False))),
                }
            vids = res.get("videos") or []
            out_v = []
            limit_per = 32 if len(rotated) == 1 else max(6, 28 // max(1, len(rotated)) + 3)
            for idx_v, v in enumerate(vids[:limit_per]):
                vc = dict(v)
                if not vc.get("uploader"):
                    vc["uploader"] = res.get("name") or c_obj.get("name") or ""
                if not vc.get("uploader_path"):
                    vc["uploader_path"] = res.get("path") or c_obj.get("path") or ""
                if not vc.get("uploader_verified") and res.get("verified"):
                    vc["uploader_verified"] = True
                vc["_sub_creator"] = res.get("name") or c_obj.get("name") or ""
                vc["_sub_slot"] = idx_v
                out_v.append(vc)
            return out_v
        except Exception:
            return []

    merged = []
    seen_vids = set()
    with ThreadPoolExecutor(max_workers=min(5, max(1, len(rotated)))) as pool:
        for creator_vids in pool.map(_fetch_creator, rotated):
            for v in creator_vids:
                vid = str(v.get("id") or "").strip()
                if vid and vid not in seen_vids:
                    seen_vids.add(vid)
                    merged.append(v)

    if avatar_updates:
        with _SUBS_LOCK:
            cur_subs = _load_subscriptions_unlocked()
            dirty = False
            for s in cur_subs:
                up = avatar_updates.get(s.get("id") or s.get("name"))
                if up:
                    for k_u, v_u in up.items():
                        if v_u and s.get(k_u) != v_u:
                            s[k_u] = v_u
                            dirty = True
            if dirty:
                _save_subscriptions_unlocked(cur_subs)
                creators = cur_subs

    if len(rotated) > 1 and sort == "newest":
        merged.sort(key=lambda v: (_parse_relative_age_seconds(v.get("added")), int(v.get("_sub_slot") or 0)))
    elif len(rotated) > 1 and sort == "mostviewed":
        merged.sort(key=lambda v: int(v.get("views") or 0), reverse=True)
    elif len(rotated) > 1 and sort == "rating":
        merged.sort(key=lambda v: float(v.get("rating_percent") or 0.0), reverse=True)
    elif len(rotated) > 1 and sort == "longest":
        merged.sort(key=lambda v: int(v.get("duration_seconds") or 0), reverse=True)

    final_vids = merged[:40]
    out = {
        "ok": True,
        "creators": creators,
        "active_filter": cf or "all",
        "sort": sort,
        "page": page,
        "count": len(final_vids),
        "videos": final_vids,
    }
    if final_vids:
        cache_set(cache_k, out)
    return out


_LAST_EXPORTED_BACKUP = {"filename": "PH-Explorer-Backup.phebackup", "bytes": b""}


def export_server_backup_data():
    """Collect all disk-backed user data (excluding machine secrets) for 1-click .phebackup export."""
    with _COLLECTIONS_LOCK:
        cols = _load_collections_unlocked()
    with _TASTE_LOCK:
        taste = _load_taste_unlocked()
    with _SUBS_LOCK:
        subs = _load_subscriptions_unlocked()
    with _SUPPORT_LOCK:
        sup_cfg = _load_support_config()
    themes = get_saved_ui_themes()
    net_cfg = get_net_config()
    dl_cfg = get_download_config()
    dl_meta = load_downloads_index()
    return {
        "ok": True,
        "schema": "ph-explorer-backup-v1",
        "app_version": APP_VERSION,
        "exported_at": int(time.time()),
        "server_data": {
            "collections": cols,
            "taste_profile": taste,
            "following": subs,
            "uid_support": {
                "enabled": bool(sup_cfg.get("enabled", False)),
                "uid": str(sup_cfg.get("uid") or "").strip().upper(),
                "inbox_secret": str(sup_cfg.get("inbox_secret") or "").strip(),
            },
            "ui_themes": {
                "active_id": themes.get("active_id") or "carbon-default",
                "active_tokens": themes.get("active_tokens") or {},
                "element_overrides": themes.get("element_overrides") or {},
                "ui_groups": themes.get("ui_groups") or [],
                "custom_themes": themes.get("custom_themes") or [],
            },
            "net_config": net_cfg,
            "download_config": dl_cfg,
            "offline_library_meta": dl_meta,
        },
    }


def save_backup_file_to_device(payload):
    """Save a .phebackup bundle directly to Android's public Downloads folder (via Chaquopy MediaStore) or Desktop Downloads dir."""
    data = payload if isinstance(payload, dict) else {}
    raw_name = str(data.get("filename") or f"PH-Explorer-Backup-{time.strftime('%Y-%m-%d')}.phebackup").strip()
    safe_name = re.sub(r"[^A-Za-z0-9._-]", "_", raw_name) or "PH-Explorer-Backup.phebackup"
    if not safe_name.lower().endswith((".phebackup", ".json")):
        safe_name += ".phebackup"

    if isinstance(data.get("raw_json"), str) and data["raw_json"].strip():
        raw_bytes = data["raw_json"].encode("utf-8")
    elif isinstance(data.get("bundle"), dict):
        raw_bytes = json.dumps(data["bundle"], ensure_ascii=False, indent=2).encode("utf-8")
    else:
        raise ValueError("Missing backup bundle payload")

    _LAST_EXPORTED_BACKUP["filename"] = safe_name
    _LAST_EXPORTED_BACKUP["bytes"] = raw_bytes

    saved_public = False
    location_label = ""

    if IS_ANDROID:
        try:
            from com.chaquo.python import Python as _ChaquopyPython
            from java import jclass as _jclass

            ctx = _ChaquopyPython.getPlatform().getApplication()
            BuildVersion = _jclass("android.os.Build$VERSION")
            Environment = _jclass("android.os.Environment")
            if int(BuildVersion.SDK_INT) >= 29:
                ContentValues = _jclass("android.content.ContentValues")
                MediaDownloads = _jclass("android.provider.MediaStore$Downloads")
                resolver = ctx.getContentResolver()
                vals = ContentValues()
                vals.put("_display_name", safe_name)
                vals.put("mime_type", "application/octet-stream")
                vals.put("relative_path", Environment.DIRECTORY_DOWNLOADS)
                vals.put("is_pending", 1)
                uri = resolver.insert(MediaDownloads.EXTERNAL_CONTENT_URI, vals)
                if uri is not None:
                    out_s = resolver.openOutputStream(uri)
                    if out_s is not None:
                        try:
                            out_s.write(raw_bytes)
                            out_s.flush()
                        finally:
                            out_s.close()
                    done_vals = ContentValues()
                    done_vals.put("is_pending", 0)
                    resolver.update(uri, done_vals, None, None)
                    saved_public = True
                    location_label = f"Phone Downloads/{safe_name}"
            if not saved_public:
                pub_dir = str(Environment.getExternalStoragePublicDirectory(Environment.DIRECTORY_DOWNLOADS).getAbsolutePath())
                if pub_dir:
                    os.makedirs(pub_dir, exist_ok=True)
                    pub_dest = os.path.join(pub_dir, safe_name)
                    with open(pub_dest, "wb") as pf:
                        pf.write(raw_bytes)
                    saved_public = True
                    location_label = f"Phone Downloads/{safe_name}"
        except Exception:
            saved_public = False

    ensure_downloads_dir()
    local_copy = os.path.join(DOWNLOADS_DIR, safe_name)
    try:
        with open(local_copy, "wb") as lf:
            lf.write(raw_bytes)
        if not location_label:
            location_label = local_copy
    except Exception as exc:
        if not saved_public:
            raise exc

    return {
        "ok": True,
        "saved": True,
        "public_downloads": saved_public,
        "filename": safe_name,
        "location": location_label,
        "bytes": len(raw_bytes),
    }


def import_server_backup_data(payload):
    """Restore or merge server-side user data from a .phebackup bundle safely and atomically."""
    data = payload if isinstance(payload, dict) else {}
    srv = data.get("server_data") if isinstance(data.get("server_data"), dict) else data
    merge_mode = str(data.get("mode") or "merge").strip().lower() != "replace"
    restored = []

    if isinstance(srv.get("collections"), list):
        incoming_cols = [c for c in srv["collections"] if isinstance(c, dict) and c.get("id")]
        with _COLLECTIONS_LOCK:
            if merge_mode:
                cur_cols = _load_collections_unlocked()
                by_cid = {str(c.get("id")): dict(c, items=list(c.get("items") or [])) for c in cur_cols if isinstance(c, dict) and c.get("id")}
                ordered_ids = [str(c.get("id")) for c in cur_cols if isinstance(c, dict) and c.get("id")]
                for inc in incoming_cols:
                    cid = str(inc.get("id"))
                    inc_items = [it for it in (inc.get("items") or []) if isinstance(it, dict) and it.get("id")]
                    if cid in by_cid:
                        seen_v = set()
                        merged_items = []
                        for it in inc_items + list(by_cid[cid].get("items") or []):
                            vid = str(it.get("id") or "")
                            if vid and vid not in seen_v:
                                seen_v.add(vid)
                                merged_items.append(it)
                        by_cid[cid]["items"] = merged_items[:500]
                        if inc.get("name") and not by_cid[cid].get("system"):
                            by_cid[cid]["name"] = inc["name"]
                    else:
                        cp = dict(inc)
                        cp["items"] = inc_items[:500]
                        by_cid[cid] = cp
                        ordered_ids.append(cid)
                _save_collections_unlocked([by_cid[cid] for cid in ordered_ids if cid in by_cid])
            else:
                _save_collections_unlocked(incoming_cols)
        restored.append("collections")

    if isinstance(srv.get("taste_profile"), dict):
        with _TASTE_LOCK:
            in_t = srv["taste_profile"]
            if merge_mode:
                base_t = _load_taste_unlocked()
                if "enabled" in in_t and bool(in_t.get("enabled")):
                    base_t["enabled"] = True
                base_t["bootstrapped"] = bool(base_t.get("bootstrapped") or in_t.get("bootstrapped"))
                base_t["updated_at"] = max(int(base_t.get("updated_at") or 0), int(in_t.get("updated_at") or 0), int(time.time()))
                for b in ("stars", "uploaders", "tags", "categories", "phrases", "keywords"):
                    if isinstance(in_t.get(b), dict):
                        dst_map = dict(base_t.get(b) or {})
                        now_merge_ts = int(time.time())
                        for tk, tv in in_t[b].items():
                            clean_k = str(tk or "").strip()[:70]
                            if not clean_k:
                                continue
                            try:
                                if isinstance(tv, dict):
                                    inc_sc = float(tv.get("score") or 0.0)
                                    inc_ts = int(tv.get("ts") or now_merge_ts)
                                    inc_hits = max(1, int(tv.get("hits") or 1))
                                    inc_path = str(tv.get("path") or "")
                                else:
                                    inc_sc = float(tv)
                                    inc_ts = now_merge_ts
                                    inc_hits = 1
                                    inc_path = ""
                            except Exception:
                                continue
                            if inc_sc <= 0:
                                continue
                            match_k = next((ek for ek in dst_map if str(ek).lower() == clean_k.lower()), clean_k)
                            cur_v = dst_map.get(match_k)
                            try:
                                if isinstance(cur_v, dict):
                                    cur_sc = float(cur_v.get("score") or 0.0)
                                    cur_ts = int(cur_v.get("ts") or 0)
                                    cur_hits = max(0, int(cur_v.get("hits") or 1))
                                    cur_path = str(cur_v.get("path") or "")
                                else:
                                    cur_sc = float(cur_v or 0.0)
                                    cur_ts = 0
                                    cur_hits = 1 if cur_sc > 0 else 0
                                    cur_path = ""
                            except Exception:
                                cur_sc, cur_ts, cur_hits, cur_path = 0.0, 0, 0, ""
                            merged_sc = round(min(250.0, max(cur_sc, inc_sc) + min(cur_sc, inc_sc) * 0.35), 3)
                            entry_d = {
                                "score": merged_sc,
                                "ts": max(cur_ts, inc_ts, now_merge_ts),
                                "hits": max(1, cur_hits + inc_hits),
                            }
                            if cur_path or inc_path:
                                entry_d["path"] = cur_path or inc_path
                            dst_map[match_k] = entry_d
                        base_t[b] = dst_map
                if isinstance(in_t.get("watched_meta"), dict):
                    wm = dict(base_t.get("watched_meta") or {})
                    wm.update(in_t["watched_meta"])
                    base_t["watched_meta"] = wm
                for a, cap in (("searches", 80), ("watched_ids", 800), ("muted_terms", 200)):
                    if isinstance(in_t.get(a), list):
                        seen_a = set()
                        merged_a = []
                        for x in list(in_t[a]) + list(base_t.get(a) or []):
                            sx = str(x or "").strip()
                            if sx and sx not in seen_a:
                                seen_a.add(sx)
                                merged_a.append(sx)
                        base_t[a] = merged_a[:cap]
                if isinstance(in_t.get("duration_samples"), list):
                    ds = [int(x) for x in (list(in_t["duration_samples"]) + list(base_t.get("duration_samples") or [])) if isinstance(x, (int, float)) and x > 0]
                    base_t["duration_samples"] = ds[:160]
                base_t["signal_count"] = max(
                    int(base_t.get("signal_count") or 0) + int(in_t.get("signal_count") or 0),
                    len(base_t.get("watched_ids") or []) + len(base_t.get("searches") or []),
                )
            else:
                base_t = _empty_taste_profile(enabled=True, wiped_at=0)
                for k in ("enabled", "updated_at", "wiped_at", "bootstrapped", "signal_count"):
                    if k in in_t:
                        base_t[k] = in_t[k]
                for b in ("stars", "uploaders", "tags", "categories", "phrases", "keywords", "watched_meta"):
                    if isinstance(in_t.get(b), dict):
                        base_t[b] = in_t[b]
                for a in ("searches", "watched_ids", "duration_samples", "muted_terms"):
                    if isinstance(in_t.get(a), list):
                        base_t[a] = in_t[a]
            _save_taste_unlocked(base_t)
        _invalidate_recs_cache()
        restored.append("taste_profile")

    if isinstance(srv.get("following"), list):
        inc_subs = [x for x in srv["following"] if isinstance(x, dict) and (x.get("name") or x.get("path"))]
        with _SUBS_LOCK:
            if merge_mode:
                cur_subs = _load_subscriptions_unlocked()
                seen_sk = set()
                merged_subs = []
                for s in inc_subs + cur_subs:
                    sk = (str(s.get("path") or "").strip().strip("/").lower()) or str(s.get("name") or "").strip().lower()
                    if sk and sk not in seen_sk:
                        seen_sk.add(sk)
                        merged_subs.append(s)
                _save_subscriptions_unlocked(merged_subs[:300])
            else:
                _save_subscriptions_unlocked(inc_subs[:300])
        restored.append("following")

    if isinstance(srv.get("uid_support"), dict):
        inc_sup = srv["uid_support"]
        inc_uid = str(inc_sup.get("uid") or "").strip().upper()
        inc_sec = str(inc_sup.get("inbox_secret") or "").strip()
        if _UID_VALID_RE.match(inc_uid) and len(inc_sec) >= 16:
            with _SUPPORT_LOCK:
                cur_sup = _load_support_config()
                cur_sup["uid"] = inc_uid
                cur_sup["inbox_secret"] = inc_sec
                cur_sup["enabled"] = bool(inc_sup.get("enabled", True))
                _save_support_config(cur_sup)
            restored.append("uid_support")

    if isinstance(srv.get("ui_themes"), dict):
        inc_th = srv["ui_themes"]
        if merge_mode:
            cur_th = get_saved_ui_themes()
            by_tid = {str(t.get("id")): t for t in (cur_th.get("custom_themes") or []) if isinstance(t, dict) and t.get("id")}
            for t in (inc_th.get("custom_themes") or []):
                if isinstance(t, dict) and t.get("id"):
                    by_tid[str(t["id"])] = t
            by_gid = {str(g.get("id")): g for g in (cur_th.get("ui_groups") or []) if isinstance(g, dict) and g.get("id")}
            for g in (inc_th.get("ui_groups") or []):
                if isinstance(g, dict) and g.get("id"):
                    by_gid[str(g["id"])] = g
            merged_ov = dict(cur_th.get("element_overrides") or {})
            if isinstance(inc_th.get("element_overrides"), dict):
                merged_ov.update(inc_th["element_overrides"])
            use_inc_active = (inc_th.get("active_id") and inc_th.get("active_id") != "carbon-default") or (cur_th.get("active_id") in (None, "", "carbon-default"))
            save_ui_themes_payload({
                "active_id": (inc_th.get("active_id") if use_inc_active else cur_th.get("active_id")) or "carbon-default",
                "active_tokens": (inc_th.get("active_tokens") if use_inc_active else cur_th.get("active_tokens")) or {},
                "element_overrides": merged_ov,
                "ui_groups": list(by_gid.values()),
                "custom_themes": list(by_tid.values()),
            })
        else:
            save_ui_themes_payload(inc_th)
        restored.append("ui_themes")

    if isinstance(srv.get("net_config"), dict):
        try:
            set_net_config(srv["net_config"])
            restored.append("net_config")
        except Exception:
            pass

    if isinstance(srv.get("download_config"), dict):
        try:
            cfg_in = dict(srv["download_config"])
            cfg_in.pop("folder", None)  # Do not overwrite device-specific download directory path across OSes!
            update_download_config(cfg_in)
            restored.append("download_config")
        except Exception:
            pass

    if isinstance(srv.get("offline_library_meta"), list):
        # Merge watch progress & matched metadata onto matching .mp4 files that actually exist on this device
        by_fn = {str(e.get("filename") or ""): e for e in srv["offline_library_meta"] if isinstance(e, dict) and e.get("filename")}
        by_id = {str(e.get("id") or ""): e for e in srv["offline_library_meta"] if isinstance(e, dict) and e.get("id") and not str(e.get("id")).startswith("local-")}
        with _DOWNLOAD_LOCK:
            cur_idx = load_downloads_index()
            changed_dl = False
            for ent in cur_idx:
                src_m = by_fn.get(ent.get("filename") or "") or by_id.get(ent.get("id") or "")
                if src_m:
                    for fld in ("title", "uploader", "uploader_path", "stars", "tags", "duration", "duration_seconds"):
                        if src_m.get(fld) and (not ent.get(fld) or ent.get("uploader") == "Offline Library"):
                            ent[fld] = src_m[fld]
                            changed_dl = True
                    if int(src_m.get("progress_sec") or 0) > int(ent.get("progress_sec") or 0):
                        ent["progress_sec"] = int(src_m["progress_sec"])
                        changed_dl = True
            if changed_dl:
                save_downloads_index(cur_idx)
                restored.append("offline_library_meta")

    with _CACHE_LOCK:
        for ck in list(_CACHE.keys()):
            if str(ck).startswith("following_feed:"):
                _CACHE.pop(ck, None)

    return {"ok": True, "restored": restored}


# ============================================================================
# DISK-BACKED FAVORITES & CUSTOM VIDEO COLLECTIONS (Downloads/collections.json)
# ============================================================================
_COLLECTIONS_LOCK = threading.RLock()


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
_SUPPORT_LOCK = threading.RLock()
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

    px_op = _get_system_proxy_opener()
    if px_op is not None:
        req = urllib.request.Request(url, data=data_bytes, headers=hdrs, method=method)
        try:
            with px_op.open(req, timeout=timeout) as resp:
                raw = resp.read().decode("utf-8", "ignore")
                return json.loads(raw) if raw else {}, resp.status
        except urllib.error.HTTPError as exc:
            err_body = ""
            try:
                err_body = exc.read().decode("utf-8", "ignore")
                return json.loads(err_body), exc.code
            except Exception:
                return {"error": err_body or f"Relay HTTP {exc.code}"}, exc.code

    # DoH-aware HTTPS/HTTP request so Support Chat & Broadcasts work even when ISP DNS blocks *.workers.dev
    sp = urllib.parse.urlsplit(url)
    scheme = (sp.scheme or "https").lower()
    host = sp.hostname or ""
    port = sp.port or (443 if scheme == "https" else 80)
    path_q = (sp.path or "/") + (f"?{sp.query}" if sp.query else "")
    req_hdrs = dict(hdrs)
    if data_bytes is not None:
        req_hdrs["Content-Length"] = str(len(data_bytes))
    conn, was_reused = _ka_checkout(scheme, host, port, timeout)
    try:
        conn.request(method, path_q, body=data_bytes, headers=req_hdrs)
        resp = conn.getresponse()
        st_code = resp.status
        rhdrs = {k.lower(): v for k, v in resp.getheaders()}
        raw_b = _decompress_http_body(resp.read(), rhdrs.get("content-encoding", ""))
        if "close" not in rhdrs.get("connection", "").lower() and not resp.will_close:
            _ka_checkin(scheme, host, port, conn)
        else:
            conn.close()
    except Exception:
        try:
            conn.close()
        except Exception:
            pass
        if not was_reused:
            raise
        conn2, _ = _ka_checkout(scheme, host, port, timeout)
        try:
            conn2.request(method, path_q, body=data_bytes, headers=req_hdrs)
            resp = conn2.getresponse()
            st_code = resp.status
            rhdrs = {k.lower(): v for k, v in resp.getheaders()}
            raw_b = _decompress_http_body(resp.read(), rhdrs.get("content-encoding", ""))
        finally:
            try:
                conn2.close()
            except Exception:
                pass
    raw_txt = raw_b.decode("utf-8", "ignore")
    try:
        parsed_json = json.loads(raw_txt) if raw_txt else {}
    except Exception:
        parsed_json = {"error": raw_txt or f"Relay HTTP {st_code}"} if st_code >= 400 else {}
    return parsed_json, st_code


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
    res["total_unread"] = sum(
        int(t.get("unread_count") or 0)
        for t in all_threads
        if isinstance(t, dict) and not bool(t.get("archived"))
    )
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
    with _SUPPORT_LOCK:
        if clean_ts and _BROADCAST_IMG_CACHE.get("ts_key") == clean_ts and _BROADCAST_IMG_CACHE.get("bytes"):
            return _BROADCAST_IMG_CACHE["bytes"], _BROADCAST_IMG_CACHE["ctype"]

    url = f"{base}/v1/broadcast/image" + (f"?t={urllib.parse.quote(clean_ts)}" if clean_ts else "")
    raw, rhdrs = ka_fetch_bytes(
        url,
        headers={"Accept-Encoding": "identity"},
        timeout=12,
        retries=1,
    )
    ctype = rhdrs.get("content-type") or "image/jpeg"
    if clean_ts and len(raw) <= 1024 * 1024:
        with _SUPPORT_LOCK:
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
    with _SUPPORT_LOCK:
        _BROADCAST_IMG_CACHE["ts_key"] = ""
        _BROADCAST_IMG_CACHE["bytes"] = b""
    cache_set("support_public_broadcast", {"broadcast": res.get("broadcast")})
    return res


def admin_delete_support_thread(uid):
    cfg = _load_support_config()
    clean_uid = str(uid or "").strip().upper()
    if not _UID_VALID_RE.match(clean_uid):
        raise ValueError("Invalid UID format (expected PHE-XXXX-XXXX)")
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
WHISPER_MODES = ("super", "parakeet", "tiny", "base", "small", "multi", "translate")
_PARAKEET_V3_MODEL_ID = "nemo-parakeet-tdt-0.6b-v3"
_PARAKEET_V2_MODEL_ID = "nemo-parakeet-tdt-0.6b-v2"
_PARAKEET_PIPELINE = None
_PARAKEET_LOADED_ID = ""
_ONNX_ASR_AVAILABLE = None
_ALLOWED_SUB_LANGS = {
    "same", "en", "ru", "ar", "es", "de", "fr", "pt", "it",
    "pl", "uk", "tr", "nl", "ja", "ko", "zh-CN", "zh", "hi",
}
_SUB_LANG_FULL_NAMES = {
    "en": "English",
    "ru": "Russian",
    "ar": "Arabic",
    "es": "Spanish",
    "de": "German",
    "fr": "French",
    "pt": "Portuguese",
    "it": "Italian",
    "pl": "Polish",
    "uk": "Ukrainian",
    "tr": "Turkish",
    "nl": "Dutch",
    "ja": "Japanese",
    "ko": "Korean",
    "zh-CN": "Simplified Chinese",
    "hi": "Hindi",
}
_LLAMA_LLM_LOCK = threading.RLock()
_LLAMA_LLM_PROC = None
_LLAMA_LLM_PORT = 0
_LLAMA_LAST_USED_TS = 0.0
_LLAMA_IDLE_WATCHDOG_STARTED = False
_LLAMA_IDLE_TIMEOUT_SEC = 900.0
_LOOPBACK_NO_PROXY_OPENER = urllib.request.build_opener(urllib.request.ProxyHandler({}))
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
    "[moaning]",
    "(moaning)",
    "[sighs]",
    "(sighs)",
    "[groans]",
    "(groans)",
    "[heavy breathing]",
    "(heavy breathing)",
}
_HALLUCINATION_RE = re.compile(
    r"^(?:"
    r"thanks?\s+(?:you\s+)?(?:so\s+much\s+|very\s+much\s+)?for\s+watching[!.,\s]*|"
    r"(?:please\s+)?(?:like\s+and\s+)?subscribe[!.,\s]*|"
    r"don'?t\s+forget\s+to\s+(?:like\s+and\s+)?subscribe[!.,\s]*|"
    r"subtitles?\s+(?:by|created\s+by|provided\s+by)\b.*|"
    r"transcribed\s+by\b.*|"
    r".*\bamara\.org\b.*|"
    r"copyright\s+\d{4}\b.*|"
    r"www\.[a-z0-9.-]+\.[a-z]{2,}.*|"
    r"see\s+you\s+(?:in\s+the\s+)?next\s+(?:video|time)[!.,\s]*"
    r")$",
    re.I,
)
_PURE_VOCALIZATION_RE = re.compile(
    r"^(?:[\s,!.?…-]*(?:uh+|ah+|oh+|mm+|hmm+|mhm+|eh+|ha+|hah+|ugh+|ooh+|aah+|ay+|aye+))+[\s,!.?…-]*$",
    re.I,
)
_NONSPEECH_TAG_RE = re.compile(
    r"(?:\[\s*(?:music|applause|laughter|singing|sighs?|groans?|moans?|moaning|panting|breathing|silence|blank_audio|inaudible)[^\]]*\]"
    r"|\(\s*(?:music|applause|laughter|singing|sighs?|groans?|moans?|moaning|panting|breathing|silence|inaudible)[^)]*\)"
    r"|[♪♫♬♩]+)",
    re.I,
)


def _parakeet_hf_cache_dir():
    return os.path.join(TOOLS_DIR, "models", "hf_cache")


def _has_onnx_asr():
    global _ONNX_ASR_AVAILABLE
    if IS_ANDROID:
        return False
    if _ONNX_ASR_AVAILABLE is None:
        try:
            import importlib.util
            _ONNX_ASR_AVAILABLE = bool(
                importlib.util.find_spec("onnx_asr") is not None
                and importlib.util.find_spec("onnxruntime") is not None
            )
        except Exception:
            _ONNX_ASR_AVAILABLE = False
    return _ONNX_ASR_AVAILABLE


def _detect_cached_parakeet_model_id():
    if not _has_onnx_asr():
        return ""
    hf_dir = _parakeet_hf_cache_dir()
    for repo_dir, model_id in (
        ("models--istupakov--parakeet-tdt-0.6b-v3-onnx", _PARAKEET_V3_MODEL_ID),
        ("models--istupakov--parakeet-tdt-0.6b-v2-onnx", _PARAKEET_V2_MODEL_ID),
    ):
        p_repo = os.path.join(hf_dir, repo_dir, "snapshots")
        if not os.path.isdir(p_repo):
            continue
        for root, _, files in os.walk(p_repo):
            for fn in files:
                if "encoder" in fn and fn.endswith(".onnx") and os.path.getsize(os.path.join(root, fn)) > 50_000_000:
                    return model_id
    return ""


def _parakeet_model_ready():
    return bool(_detect_cached_parakeet_model_id())


def _normalize_sub_target_lang(tl):
    raw = str(tl or "same").strip()
    if not raw or raw.lower() in ("same", "orig", "original", "auto"):
        return "same"
    if raw.lower() in ("zh-cn", "zh_cn", "zh"):
        return "zh-CN"
    low = raw.lower()
    return low if low in _ALLOWED_SUB_LANGS else "same"


def _resolve_llama_server_and_gguf():
    if IS_ANDROID:
        return "", ""
    local_srv = os.path.join(TOOLS_DIR, "llama", "llama-server.exe" if os.name == "nt" else "llama-server")
    srv_bin = local_srv if os.path.isfile(local_srv) else (shutil.which("llama-server") or "")
    gguf_p = os.path.join(TOOLS_DIR, "models", "Qwen3-1.7B-Q4_K_M.gguf")
    if not (srv_bin and os.path.isfile(gguf_p) and os.path.getsize(gguf_p) > 500_000_000):
        return "", ""
    return srv_bin, gguf_p


def _stop_local_dialogue_llm():
    global _LLAMA_LLM_PROC, _LLAMA_LLM_PORT
    with _LLAMA_LLM_LOCK:
        proc = _LLAMA_LLM_PROC
        _LLAMA_LLM_PROC = None
        _LLAMA_LLM_PORT = 0
        if proc is not None:
            try:
                proc.terminate()
                proc.wait(timeout=2)
            except Exception:
                try:
                    proc.kill()
                except Exception:
                    pass


import atexit as _atexit_mod
_atexit_mod.register(_stop_local_dialogue_llm)


def _llama_idle_watchdog_loop():
    while True:
        time.sleep(60.0)
        with _LLAMA_LLM_LOCK:
            if (
                _LLAMA_LLM_PROC is not None
                and _LLAMA_LLM_PROC.poll() is None
                and _LLAMA_LAST_USED_TS > 0
                and (time.time() - _LLAMA_LAST_USED_TS) > _LLAMA_IDLE_TIMEOUT_SEC
            ):
                _stop_local_dialogue_llm()


def _ensure_local_dialogue_llm_port():
    """Lazy-start a local loopback-only llama-server hosting Qwen3-1.7B for context-aware colloquial subtitle translation."""
    global _LLAMA_LLM_PROC, _LLAMA_LLM_PORT, _LLAMA_LAST_USED_TS, _LLAMA_IDLE_WATCHDOG_STARTED
    srv_bin, gguf_p = _resolve_llama_server_and_gguf()
    if not srv_bin or not gguf_p:
        return 0
    with _LLAMA_LLM_LOCK:
        _LLAMA_LAST_USED_TS = time.time()
        if not _LLAMA_IDLE_WATCHDOG_STARTED:
            _LLAMA_IDLE_WATCHDOG_STARTED = True
            threading.Thread(target=_llama_idle_watchdog_loop, name="LlamaIdleWatchdog", daemon=True).start()
        if _LLAMA_LLM_PROC is not None and _LLAMA_LLM_PROC.poll() is None and _LLAMA_LLM_PORT > 0:
            return _LLAMA_LLM_PORT
        _stop_local_dialogue_llm()
        with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
            s.bind(("127.0.0.1", 0))
            port = int(s.getsockname()[1])
        threads = max(2, min(6, max(2, (os.cpu_count() or 4) - 2)))
        cmd = [
            srv_bin,
            "--host", "127.0.0.1",
            "--port", str(port),
            "-m", gguf_p,
            "-c", "2048",
            "-t", str(threads),
            "-np", "1",
            "--reasoning-budget", "0",
        ]
        kw = {"stdin": subprocess.DEVNULL, "stdout": subprocess.DEVNULL, "stderr": subprocess.DEVNULL}
        if os.name == "nt":
            kw["creationflags"] = getattr(subprocess, "CREATE_NO_WINDOW", 0)
        proc = subprocess.Popen(cmd, **kw)
        deadline = time.time() + 24.0
        ready = False
        while time.time() < deadline:
            if proc.poll() is not None:
                break
            try:
                with _LOOPBACK_NO_PROXY_OPENER.open(f"http://127.0.0.1:{port}/health", timeout=0.6) as hr:
                    if hr.status == 200:
                        ready = True
                        break
            except Exception:
                pass
            time.sleep(0.22)
        if not ready:
            try:
                proc.kill()
            except Exception:
                pass
            return 0
        _LLAMA_LLM_PROC = proc
        _LLAMA_LLM_PORT = port
        _LLAMA_LAST_USED_TS = time.time()
        return port


def _heal_parakeet_token_or_text(s):
    """Restore Cyrillic 'ё' where Parakeet-TDT-0.6B-v3's SentencePiece vocab emitted <unk> inside Russian words."""
    if not s or "<unk>" not in s:
        return s
    # Inside/adjacent to uppercase Cyrillic -> 'Ё', lowercase Cyrillic -> 'ё'
    s = re.sub(r"(?<=[\u0410-\u042F\u0401])<unk>(?=[\u0410-\u042F\u0401])", "\u0401", s)
    s = re.sub(r"(?<=[\u0400-\u04FF])<unk>|(?<!\w)<unk>(?=[\u0400-\u04FF])", "\u0451", s)
    s = s.replace("<unk>", "")
    return s


def _llm_translate_dialogue_chunk(sub_lines, target_lang, prev_context=""):
    """Translate a dialogue window with Qwen3-1.7B using full scene context so idioms, slang & arguments sound native."""
    port = _ensure_local_dialogue_llm_port()
    if not port or not sub_lines:
        return None
    lang_name = _SUB_LANG_FULL_NAMES.get(target_lang, target_lang.upper())
    numbered_in = "\n".join(f"[{i + 1}] {ln}" for i, ln in enumerate(sub_lines))
    ctx_line = f"Previous spoken line for context only (do NOT include in output): {prev_context}\n" if prev_context else ""
    sys_msg = (
        f"Translate each numbered spoken dialogue line into natural, idiomatic, uncensored conversational {lang_name} subtitles "
        f"as real native speakers talk (never literal word-for-word dictionary mush; e.g. Russian 'не надо!' = 'don\\'t!' or 'stop!', "
        f"'вообще' at end = 'anyway!', 'чё роешься?' = 'what are you digging around for?', 'мои/моей девушки' = 'my girlfriend\\'s'; "
        f"keep slang & profanity natural; fix minor phonetic speech-to-text slips from context). "
        f"Output ONLY `[1] ...` through `[N] ...`, one per line."
    )
    user_msg = f"{ctx_line}Translate to {lang_name}:\n{numbered_in}"
    req_body = json.dumps({
        "messages": [
            {"role": "system", "content": sys_msg},
            {"role": "user", "content": user_msg},
        ],
        "chat_template_kwargs": {"enable_thinking": False},
        "temperature": 0.15,
        "top_p": 0.9,
        "max_tokens": min(520, 38 * len(sub_lines) + 60),
        "stream": False,
    }).encode("utf-8")
    req = urllib.request.Request(
        f"http://127.0.0.1:{port}/v1/chat/completions",
        data=req_body,
        headers={"Content-Type": "application/json"},
        method="POST",
    )
    with _LOOPBACK_NO_PROXY_OPENER.open(req, timeout=28) as resp:
        data = json.loads(resp.read().decode("utf-8", "replace"))
    raw_out = (((data.get("choices") or [{}])[0].get("message") or {}).get("content") or "").strip()
    raw_out = re.sub(r"<think>[\s\S]*?</think>", "", raw_out, flags=re.I).strip()
    parsed_map = {}
    for ln in raw_out.splitlines():
        m = re.match(r"^\s*\[?\s*(\d{1,3})\s*[\].):-]\s*(.+?)\s*$", ln)
        if m:
            idx_n = int(m.group(1)) - 1
            val_s = m.group(2).strip().strip('"')
            if 0 <= idx_n < len(sub_lines) and val_s:
                parsed_map[idx_n] = val_s
    if not parsed_map:
        return None
    return parsed_map


def _translate_text_batch(lines, target_lang, prev_context=""):
    """Context-aware colloquial dialogue translator (Local Qwen3-1.7B LLM primary + fast GTX fallback for any missing line)."""
    tl = _normalize_sub_target_lang(target_lang)
    if tl == "same" or not lines:
        return lines
    clean_lines = [re.sub(r"[\r\n]+", " ", _heal_parakeet_token_or_text(str(s or ""))).strip() for s in lines]
    if not any(clean_lines):
        return lines

    def _call_gtx(query_text):
        url = "https://translate.googleapis.com/translate_a/single?" + urllib.parse.urlencode({
            "client": "gtx",
            "sl": "auto",
            "tl": tl,
            "dt": "t",
            "q": query_text,
        })
        raw_b, _ = ka_fetch_bytes(url, headers={"User-Agent": "Mozilla/5.0"}, timeout=9, retries=1)
        data = json.loads(raw_b.decode("utf-8", "replace"))
        detected_sl = str(data[2] if (isinstance(data, list) and len(data) > 2 and data[2]) else "").lower()
        full_txt = "".join(seg[0] for seg in ((data[0] if isinstance(data, list) and data else []) or []) if seg and seg[0])
        return full_txt, detected_sl

    out = list(clean_lines)
    # Use local Qwen3-1.7B Contextual Dialogue LLM on live subtitle windows (up to 36 cues); GTX fills any missing line or huge 300-cue VTT dumps
    use_local_llm = len(clean_lines) <= 36 and bool(_resolve_llama_server_and_gguf()[0])
    chunk_size = 14 if use_local_llm else 28
    rolling_ctx = prev_context

    for base_i in range(0, len(clean_lines), chunk_size):
        sub = clean_lines[base_i : base_i + chunk_size]
        missing_indices = list(range(len(sub)))

        if use_local_llm:
            try:
                llm_map = _llm_translate_dialogue_chunk(sub, tl, prev_context=rolling_ctx)
                if llm_map:
                    missing_indices = []
                    for k in range(len(sub)):
                        if k in llm_map and llm_map[k]:
                            out[base_i + k] = llm_map[k]
                        elif sub[k]:
                            missing_indices.append(k)
            except Exception:
                missing_indices = list(range(len(sub)))

        if missing_indices:
            try:
                if len(missing_indices) == len(sub):
                    joined = "\n".join(sub)
                    trans_txt, det_sl = _call_gtx(joined)
                    if not (det_sl and det_sl.split("-")[0] == tl.lower().split("-")[0]):
                        parts = [p.strip() for p in trans_txt.split("\n")]
                        if len(parts) == len(sub) and all(parts):
                            for k, val in enumerate(parts):
                                out[base_i + k] = val
                            missing_indices = []
                for k in missing_indices:
                    single_ln = sub[k]
                    if not single_ln:
                        continue
                    t1, d1 = _call_gtx(single_ln)
                    if d1 and d1.split("-")[0] == tl.lower().split("-")[0]:
                        continue
                    if t1.strip():
                        out[base_i + k] = t1.strip()
            except Exception:
                pass

        if sub:
            rolling_ctx = sub[-1]
    return out


def _translate_subtitle_cues(cues, target_lang, prev_context=""):
    tl = _normalize_sub_target_lang(target_lang)
    if tl == "same" or not cues:
        return cues
    texts = [str(c.get("text") or "") for c in cues]
    translated = _translate_text_batch(texts, tl, prev_context=prev_context)
    out_cues = []
    for c, new_txt in zip(cues, translated):
        cp = dict(c)
        cp["text"] = new_txt or c.get("text") or ""
        out_cues.append(cp)
    return out_cues


def _is_non_lexical_moan_or_hallucination(txt, avg_prob=None):
    """Filter non-lexical adult-audio vocalizations, single-syllable moan bursts, and Whisper boilerplate hallucinations."""
    clean = (txt or "").strip()
    if not clean:
        return True
    low = clean.lower().strip()
    if low in _SUB_JUNK or "blank_audio" in low:
        return True
    if _HALLUCINATION_RE.match(low):
        return True
    # Drop 4+ consecutive word/syllable repetition loops (e.g. "oh oh oh oh", "yeah yeah yeah yeah")
    if re.search(r"(\b\S+\b)(?:[\s,!.?…-]+\1){3,}", low):
        return True
    # Pure non-lexical breathing/moaning filler ("ah", "uh", "mm", "uh, ah, mm"):
    # Keep short expressive "oh!" ONLY if confidence is high; drop multi-moan strings or low-confidence gasps
    if _PURE_VOCALIZATION_RE.match(low):
        words = re.findall(r"[a-z]+", low)
        if not words:
            return True
        if all(w in ("uh", "uhh", "ah", "ahh", "aah", "mm", "mmm", "hmm", "eh", "ugh", "ha", "hah", "ay", "aye") for w in words):
            return True
        if len(words) >= 2:
            return True
        if avg_prob is not None and avg_prob < 0.58:
            return True
    return False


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
    if not _resolve_ffmpeg():
        return False
    if _parakeet_model_ready():
        return True
    return bool(
        _resolve_whisper_cli()
        and any(os.path.isfile(p) for p in WHISPER_MODELS.values())
    )


def available_ai_modes():
    if not ai_tools_ready():
        return []
    return ["super"]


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


def get_ph_subtitles(vkey, target_lang="same"):
    vkey = (vkey or "").strip()
    tl = _normalize_sub_target_lang(target_lang)
    if not vkey:
        return {"available": False, "cues": []}
    ck_trans = f"phsubs:{vkey}:{tl}"
    cached_t = cache_get(ck_trans, ttl=3600)
    if cached_t is not None:
        return cached_t

    ck_raw = f"phsubs:{vkey}:same"
    base_res = cache_get(ck_raw, ttl=3600)
    if base_res is None:
        w = get_video_watch_details(vkey)
        cc_path = w.get("_cc_path") or ""
        if not cc_path:
            res = {"available": False, "cues": []}
            cache_set(ck_raw, res)
            return res
        url = urllib.parse.urljoin("https://www.pornhub.com/", cc_path)
        raw = http_get_text(
            url,
            timeout=12,
            extra_headers={"Referer": f"https://www.pornhub.com/view_video.php?viewkey={vkey}"},
        )
        cues = parse_srt_or_vtt(raw)
        base_res = {"available": bool(cues), "source": "pornhub", "label": "Official (Pornhub)", "cues": cues}
        cache_set(ck_raw, base_res)

    if not base_res.get("available") or tl == "same":
        return base_res

    trans_cues = _translate_subtitle_cues(base_res.get("cues") or [], tl)
    out_res = {
        "available": True,
        "source": "pornhub",
        "target_lang": tl,
        "label": f"Official (Pornhub -> {tl.upper()})",
        "cues": trans_cues,
    }
    cache_set(ck_trans, out_res)
    return out_res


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
    with _CACHE_LOCK:
        ent = _HLS_PLAN_CACHE.get(vkey)
    if ent and not force and time.time() - ent["ts"] < 1200:
        return ent
    if force:
        with _CACHE_LOCK:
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

    init_m = re.search(r'#EXT-X-MAP:[^\n]*URI="([^"]+)"', ct)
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
    with _CACHE_LOCK:
        if len(_HLS_PLAN_CACHE) > 120:
            _HLS_PLAN_CACHE.clear()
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
    # -mc 0 disables Whisper autoregressive context feedback loops (WhisperJAV anti-hallucination best practice)
    threads = max(2, min(6, (os.cpu_count() or 4) // 2))
    cmd = [
        whisper_bin,
        "-m", model_path,
        "-f", wav_path,
        "-t", str(threads),
        "-mc", "0",
        "-nth", "0.62",
        "-et", "2.10",
        "-lpt", "-0.80",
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
            "-vt", "0.54",
            "-vspd", "260",
            "-vsd", "230",
            "-vmsd", "6.5",
            "-vp", "100",
        ])

    clean_prompt = re.sub(r"\s+", " ", (prev_prompt or "")).strip()
    if clean_prompt and len(clean_prompt.split()) >= 3:
        cmd.extend(["--prompt", clean_prompt[-110:]])

    rc, _, err_b = _run_cancellable_subprocess(cmd, timeout=240, cancel_check=cancel_check)
    if rc != 0:
        raise RuntimeError("Whisper failed: " + err_b.decode("utf-8", "ignore")[-300:])
    with open(out_prefix + ".json", "r", encoding="utf-8", errors="ignore") as f:
        data = json.load(f)
    return data.get("transcription") or []


def _get_parakeet_pipeline():
    """Lazy-load hot in-RAM NVIDIA Parakeet-TDT-0.6B-v3 (or v2 fallback) INT8 + Silero ONNX VAD pipeline."""
    global _PARAKEET_PIPELINE, _PARAKEET_LOADED_ID
    target_id = _detect_cached_parakeet_model_id() or _PARAKEET_V3_MODEL_ID
    if _PARAKEET_PIPELINE is not None and _PARAKEET_LOADED_ID == target_id:
        return _PARAKEET_PIPELINE
    hf_dir = _parakeet_hf_cache_dir()
    os.makedirs(hf_dir, exist_ok=True)
    os.environ["HF_HUB_CACHE"] = hf_dir
    os.environ["HF_HUB_DISABLE_SYMLINKS_WARNING"] = "1"
    import onnxruntime as ort
    import onnx_asr

    threads = max(2, min(6, (os.cpu_count() or 4) // 2))
    so = ort.SessionOptions()
    so.intra_op_num_threads = threads
    so.inter_op_num_threads = 1
    vad = onnx_asr.load_vad("silero", sess_options=so)
    asr = onnx_asr.load_model(target_id, quantization="int8", sess_options=so)
    _PARAKEET_PIPELINE = asr.with_vad(
        vad,
        threshold=0.52,
        neg_threshold=0.36,
        min_speech_duration_ms=260,
        max_speech_duration_s=8.5,
        min_silence_duration_ms=220,
        speech_pad_ms=90,
    ).with_timestamps()
    _PARAKEET_LOADED_ID = target_id
    return _PARAKEET_PIPELINE


def _run_parakeet_cues(wav_path, offset, window_end, min_keep_start=0.0, cancel_check=None):
    """Run Silero VAD + NVIDIA Parakeet-TDT-0.6B-v2 INT8 with word-level cue splitting & moan/noise filtering."""
    pipe = _get_parakeet_pipeline()
    cues = []
    last_txt = None

    for seg in pipe.recognize(wav_path):
        if cancel_check and cancel_check():
            raise ConnectionAbortedError("Subtitle request cancelled by client")
        raw_seg_txt = _heal_parakeet_token_or_text(_NONSPEECH_TAG_RE.sub(" ", getattr(seg, "text", "") or ""))
        seg_txt = re.sub(r"\s+", " ", raw_seg_txt).strip(" -–—♪♫")
        if not seg_txt:
            continue

        logprobs = getattr(seg, "logprobs", None) or []
        avg_prob = None
        if logprobs:
            valid_lp = [float(x) for x in logprobs if isinstance(x, (int, float))]
            if valid_lp:
                avg_prob = math.exp(max(-15.0, min(0.0, sum(valid_lp) / len(valid_lp))))

        if avg_prob is not None and avg_prob < 0.20 and len(seg_txt.split()) <= 4:
            continue
        if _is_non_lexical_moan_or_hallucination(seg_txt, avg_prob=avg_prob):
            continue

        s_rel_start = float(getattr(seg, "start", 0.0) or 0.0)
        s_rel_end = float(getattr(seg, "end", s_rel_start + 1.5) or (s_rel_start + 1.5))
        toks = getattr(seg, "tokens", None) or []
        ts_starts = getattr(seg, "timestamps", None) or []
        ts_ends = getattr(seg, "end_timestamps", None) or []

        # Reconstruct word-level spans from SentencePiece subword tokens when available
        words = []
        if toks and ts_starts and len(toks) == len(ts_starts):
            first_ts = float(ts_starts[0] or 0.0)
            ts_base = 0.0 if (s_rel_start > 0.65 and first_ts >= s_rel_start - 0.25) else s_rel_start
            for idx_t, raw_tok in enumerate(toks):
                tok_s = str(raw_tok or "")
                if not tok_s:
                    continue
                t_st = ts_base + float(ts_starts[idx_t] or 0.0)
                t_en = (
                    ts_base + float(ts_ends[idx_t])
                    if (idx_t < len(ts_ends) and ts_ends[idx_t] is not None)
                    else (ts_base + float(ts_starts[idx_t + 1]) if idx_t + 1 < len(ts_starts) else min(s_rel_end, t_st + 0.28))
                )
                t_lp = float(logprobs[idx_t]) if (idx_t < len(logprobs) and isinstance(logprobs[idx_t], (int, float))) else -0.2
                starts_new = tok_s.startswith((" ", "\u2581")) or not words
                piece = tok_s.lstrip(" \u2581")
                if not piece:
                    continue
                if starts_new:
                    words.append({"w": piece, "st": t_st, "en": max(t_st + 0.06, t_en), "lps": [t_lp]})
                else:
                    words[-1]["w"] += piece
                    words[-1]["en"] = max(words[-1]["en"], t_en)
                    words[-1]["lps"].append(t_lp)

        sub_spans = []
        if len(words) >= 2:
            buf = []
            buf_chars = 0
            for wi, wobj in enumerate(words):
                buf.append(wobj)
                buf_chars += len(wobj["w"]) + 1
                next_gap = (words[wi + 1]["st"] - wobj["en"]) if (wi + 1 < len(words)) else 0.0
                ends_sent = wobj["w"].endswith((".", "?", "!"))
                ends_clause = wobj["w"].endswith((",", ";", ":"))
                should_break = (
                    (ends_sent and len(buf) >= 3)
                    or (ends_clause and (len(buf) >= 6 or buf_chars >= 36))
                    or (next_gap >= 0.55 and len(buf) >= 3)
                    or len(buf) >= 10
                    or buf_chars >= 50
                )
                if should_break and (wi < len(words) - 1):
                    sub_spans.append(buf)
                    buf = []
                    buf_chars = 0
            if buf:
                sub_spans.append(buf)

        raw_candidates = []
        if sub_spans:
            for sp in sub_spans:
                c_txt = re.sub(r"\s+", " ", " ".join(x["w"] for x in sp)).strip()
                all_lps = [lp for x in sp for lp in x["lps"]]
                c_prob = math.exp(max(-15.0, min(0.0, sum(all_lps) / len(all_lps)))) if all_lps else avg_prob
                raw_candidates.append((offset + max(s_rel_start, sp[0]["st"] - 0.05), offset + min(s_rel_end + 0.15, sp[-1]["en"] + 0.18), c_txt, c_prob))
        else:
            raw_candidates.append((offset + s_rel_start, offset + s_rel_end, seg_txt, avg_prob))

        for c_st, c_en, c_txt, c_prob in raw_candidates:
            c_txt = _heal_parakeet_token_or_text(_NONSPEECH_TAG_RE.sub(" ", c_txt))
            c_txt = re.sub(r"\s+", " ", c_txt).strip(" -–—♪♫")
            if _is_non_lexical_moan_or_hallucination(c_txt, avg_prob=c_prob):
                continue
            w_cnt = max(1, len(c_txt.split()))
            max_dur = max(2.0, w_cnt * 0.62 + 1.1)
            if c_en <= c_st:
                c_en = c_st + min(1.8, max_dur)
            elif c_en - c_st > max_dur:
                c_en = c_st + max_dur
            c_en = min(c_en, window_end + 0.35)
            mid = 0.5 * (c_st + c_en)
            if min_keep_start > 0.05 and mid < (min_keep_start - 0.12):
                continue
            c_st = max(c_st, min_keep_start - 0.25) if min_keep_start > 0.05 else max(0.0, c_st)
            if c_en <= c_st + 0.12:
                continue
            if cues and c_txt.lower() == (last_txt or "").lower() and c_st - cues[-1]["end"] < 1.2:
                cues[-1]["end"] = round(min(c_en, cues[-1]["start"] + max_dur + 1.0), 3)
                continue
            last_txt = c_txt
            cues.append({"start": round(c_st, 3), "end": round(c_en, 3), "text": c_txt})

    return cues


def _decode_to_wav(src_args, wav_path, cancel_check=None):
    ffmpeg_bin = _resolve_ffmpeg()
    if not ffmpeg_bin:
        raise RuntimeError("ffmpeg not found. Run python setup_ai.py first.")
    # Crisp consonant-preserving speech filter (75Hz-7.9kHz + gentle leveler; no afftdn spectral smearing!)
    cmd = [ffmpeg_bin, "-y", "-loglevel", "error"] + src_args + [
        "-vn",
        "-af", "highpass=f=75,lowpass=f=7900,dynaudnorm=f=150:g=9",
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
        if _is_non_lexical_moan_or_hallucination(txt):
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


def _subs_sidecar_path(target_id, model, target_lang="same"):
    tl = _normalize_sub_target_lang(target_lang)
    h = hashlib.sha1(f"v6:{target_id}:super:{tl}".encode("utf-8", "ignore")).hexdigest()[:20]
    return os.path.join(_subs_disk_cache_dir(), f"ai_{h}.json")


def _load_disk_ai_window(target_id, model, win_key, target_lang="same"):
    p = _subs_sidecar_path(target_id, model, target_lang=target_lang)
    if not os.path.isfile(p):
        return None
    try:
        with open(p, "r", encoding="utf-8") as f:
            d = json.load(f)
        return (d.get("windows") or {}).get(str(win_key))
    except Exception:
        return None


def _save_disk_ai_window(target_id, model, win_key, res, target_lang="same"):
    p = _subs_sidecar_path(target_id, model, target_lang=target_lang)
    try:
        d = {"target": target_id, "model": "super", "target_lang": _normalize_sub_target_lang(target_lang), "windows": {}}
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


def export_subtitles_srt(vkey="", local_file="", model="super", source="auto", target_lang="same"):
    """Export official Pornhub captions or accumulated disk-cached Super AI subtitles as a clean .srt file."""
    tl = _normalize_sub_target_lang(target_lang)
    cues = []
    fname_stem = "subtitles"
    if source in ("ph", "auto") and vkey:
        try:
            ph = get_ph_subtitles(vkey, target_lang=tl)
            if ph.get("available") and ph.get("cues"):
                cues = ph["cues"]
                fname_stem = f"{vkey}_pornhub_{tl}"
        except Exception:
            pass
    if not cues:
        target_id = f"file:{os.path.basename(local_file)}" if local_file else f"vkey:{vkey}"
        fname_stem = os.path.splitext(os.path.basename(local_file))[0] if local_file else (vkey or "subtitles")
        fname_stem = f"{fname_stem}_ai_{tl}"
        p = _subs_sidecar_path(target_id, "super", target_lang=tl)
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


def _cache_ai_result(key, res, disk_target="", model="super", win_key="", target_lang="same"):
    with _CACHE_LOCK:
        if len(_AI_SUBS_CACHE) > 3000:
            _AI_SUBS_CACHE.clear()
        _AI_SUBS_CACHE[key] = res
    if disk_target:
        _save_disk_ai_window(disk_target, model, win_key, res, target_lang=target_lang)


def get_ai_subtitle_window(vkey="", local_file="", start=0.0, model="super", target_lang="same", cancel_check=None):
    if not ai_tools_ready():
        raise RuntimeError("Local AI subtitle tools are only available on Desktop (run setup_ai.py)")
    tl = _normalize_sub_target_lang(target_lang)
    # Legacy callers passing model="translate" automatically map to target_lang="en"
    if model == "translate" and tl == "same":
        tl = "en"
    use_parakeet = _parakeet_model_ready()
    fallback_whisper_mode = (
        "multi"
        if (os.path.isfile(WHISPER_MODELS["multi_small"]) or os.path.isfile(WHISPER_MODELS["multi_base"]))
        else ("small" if os.path.isfile(WHISPER_MODELS["small"]) else ("base" if os.path.isfile(WHISPER_MODELS["base"]) else "tiny"))
    )
    start = max(0.0, float(start))
    t0 = time.time()

    def _transcribe_wav_to_cues(wav_path, actual_dur, td_dir, dec_start_s, win_end_s, min_keep_s, prev_p_txt):
        if actual_dur <= 0.3:
            return [], []
        if use_parakeet:
            base_cues = _run_parakeet_cues(
                wav_path,
                dec_start_s,
                win_end_s,
                min_keep_start=min_keep_s,
                cancel_check=cancel_check,
            )
        else:
            trans = _run_whisper(
                wav_path,
                fallback_whisper_mode,
                os.path.join(td_dir, "out"),
                prev_prompt=prev_p_txt,
                cancel_check=cancel_check,
            )
            base_cues = _clean_whisper_cues(trans, dec_start_s, win_end_s, min_keep_start=min_keep_s)
        if tl != "same" and base_cues:
            return _translate_subtitle_cues(base_cues, tl, prev_context=prev_p_txt), base_cues
        return base_cues, base_cues

    def _persist_same_and_final_window(key_prefix, win_key_id, win_start_v, win_end_v, is_last_v, final_cues, base_cues):
        if base_cues:
            _AI_LAST_PROMPT[(disk_target, "super")] = base_cues[-1]["text"]
        if tl != "same" and base_cues is not None:
            same_res = {
                "window_start": round(win_start_v, 3),
                "window_end": round(win_end_v, 3),
                "is_last": is_last_v,
                "model": "super",
                "target_lang": "same",
                "cues": base_cues,
                "elapsed": round(time.time() - t0, 2),
            }
            _cache_ai_result(
                f"{key_prefix}:same:{win_key_id}",
                same_res,
                disk_target=disk_target,
                model="super",
                win_key=win_key_id,
                target_lang="same",
            )
        res_out = {
            "window_start": round(win_start_v, 3),
            "window_end": round(win_end_v, 3),
            "is_last": is_last_v,
            "model": "super",
            "target_lang": tl,
            "cues": final_cues,
            "elapsed": round(time.time() - t0, 2),
        }
        _cache_ai_result(
            f"{key_prefix}:{tl}:{win_key_id}",
            res_out,
            disk_target=disk_target,
            model="super",
            win_key=win_key_id,
            target_lang=tl,
        )
        return res_out

    # ---------- Offline downloaded file ----------
    if local_file:
        safe = os.path.basename(local_file)
        fpath = os.path.join(DOWNLOADS_DIR, safe)
        if not os.path.isfile(fpath):
            raise RuntimeError("Local file not found")
        win_start = math.floor(start / AI_LOCAL_WINDOW) * AI_LOCAL_WINDOW
        key_prefix = f"file_v6:{safe}:super"
        key = f"{key_prefix}:{tl}:{win_start}"
        disk_target = f"file:{safe}"
        with _CACHE_LOCK:
            if key in _AI_SUBS_CACHE:
                return _AI_SUBS_CACHE[key]
        disk_hit = _load_disk_ai_window(disk_target, "super", win_start, target_lang=tl)
        if disk_hit:
            _cache_ai_result(key, disk_hit)
            return disk_hit
        if tl != "same":
            same_hit = _load_disk_ai_window(disk_target, "super", win_start, target_lang="same")
            if same_hit and isinstance(same_hit.get("cues"), list):
                tr_cues = _translate_subtitle_cues(same_hit["cues"], tl) if same_hit["cues"] else []
                res = {**same_hit, "target_lang": tl, "cues": tr_cues, "elapsed": round(time.time() - t0, 2)}
                _cache_ai_result(key, res, disk_target=disk_target, model="super", win_key=win_start, target_lang=tl)
                return res
        with _WHISPER_LOCK:
            with _CACHE_LOCK:
                if key in _AI_SUBS_CACHE:
                    return _AI_SUBS_CACHE[key]
            if cancel_check and cancel_check():
                raise ConnectionAbortedError("Subtitle request cancelled by client")
            overlap = 1.5 if win_start >= 1.5 else 0.0
            dec_start = win_start - overlap
            dec_dur = AI_LOCAL_WINDOW + overlap
            prev_p = _AI_LAST_PROMPT.get((disk_target, "super"), "") if win_start > 0 else ""
            with tempfile.TemporaryDirectory() as td:
                wav = os.path.join(td, "a.wav")
                actual = _decode_to_wav(
                    ["-ss", f"{dec_start:.3f}", "-t", f"{dec_dur:.3f}", "-i", fpath],
                    wav,
                    cancel_check=cancel_check,
                )
                eff_len = max(0.1, actual - overlap)
                win_end = win_start + eff_len
                cues, base_cues = _transcribe_wav_to_cues(wav, actual, td, dec_start, win_end, win_start, prev_p)
            return _persist_same_and_final_window(
                key_prefix,
                win_start,
                win_start,
                win_end,
                eff_len < AI_LOCAL_WINDOW - 0.5,
                cues,
                base_cues,
            )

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
            w = get_video_watch_details(vkey, force_refresh=(attempt == 1))
            raw_mp4s = w["streams"].get("_raw_mp4_map") or {}
            if not raw_mp4s:
                raise RuntimeError("No HLS or MP4 stream available for audio extraction")
            lowest_q = min(raw_mp4s.keys())
            mp4_url = raw_mp4s[lowest_q]
            win_start = math.floor(start / AI_LOCAL_WINDOW) * AI_LOCAL_WINDOW
            mp4_win_id = f"mp4_{win_start}"
            key_prefix = f"mp4_v6:{vkey}:super"
            key = f"{key_prefix}:{tl}:{mp4_win_id}"
            with _CACHE_LOCK:
                if key in _AI_SUBS_CACHE:
                    return _AI_SUBS_CACHE[key]
            disk_hit = _load_disk_ai_window(disk_target, "super", mp4_win_id, target_lang=tl)
            if disk_hit:
                _cache_ai_result(key, disk_hit)
                return disk_hit
            if tl != "same":
                same_hit = _load_disk_ai_window(disk_target, "super", mp4_win_id, target_lang="same")
                if same_hit and isinstance(same_hit.get("cues"), list):
                    tr_cues = _translate_subtitle_cues(same_hit["cues"], tl) if same_hit["cues"] else []
                    res = {**same_hit, "target_lang": tl, "cues": tr_cues, "elapsed": round(time.time() - t0, 2)}
                    _cache_ai_result(key, res, disk_target=disk_target, model="super", win_key=mp4_win_id, target_lang=tl)
                    return res
            with _WHISPER_LOCK:
                with _CACHE_LOCK:
                    if key in _AI_SUBS_CACHE:
                        return _AI_SUBS_CACHE[key]
                if cancel_check and cancel_check():
                    raise ConnectionAbortedError("Subtitle request cancelled by client")
                overlap = 1.5 if win_start >= 1.5 else 0.0
                dec_start = win_start - overlap
                dec_dur = AI_LOCAL_WINDOW + overlap
                prev_p = _AI_LAST_PROMPT.get((disk_target, "super"), "") if win_start > 0 else ""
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
                    eff_len = max(0.1, actual - overlap)
                    win_end = win_start + eff_len
                    cues, base_cues = _transcribe_wav_to_cues(wav, actual, td, dec_start, win_end, win_start, prev_p)
                return _persist_same_and_final_window(
                    key_prefix,
                    mp4_win_id,
                    win_start,
                    win_end,
                    eff_len < AI_LOCAL_WINDOW - 0.5,
                    cues,
                    base_cues,
                )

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
        hls_win_id = f"hls_{idx}"
        key_prefix = f"hls_v6:{vkey}:super"
        key = f"{key_prefix}:{tl}:{hls_win_id}"
        with _CACHE_LOCK:
            if key in _AI_SUBS_CACHE:
                return _AI_SUBS_CACHE[key]
        disk_hit = _load_disk_ai_window(disk_target, "super", hls_win_id, target_lang=tl)
        if disk_hit:
            _cache_ai_result(key, disk_hit)
            return disk_hit
        if tl != "same":
            same_hit = _load_disk_ai_window(disk_target, "super", hls_win_id, target_lang="same")
            if same_hit and isinstance(same_hit.get("cues"), list):
                tr_cues = _translate_subtitle_cues(same_hit["cues"], tl) if same_hit["cues"] else []
                res = {**same_hit, "target_lang": tl, "cues": tr_cues, "elapsed": round(time.time() - t0, 2)}
                _cache_ai_result(key, res, disk_target=disk_target, model="super", win_key=hls_win_id, target_lang=tl)
                return res

        lead_idx = idx - 1 if (idx > 0 and (segs[idx - 1]["end"] - segs[idx - 1]["start"]) <= 6.5) else idx
        dec_start = segs[lead_idx]["start"]

        try:
            urls = ([plan["init"]] if plan["init"] else []) + [s["url"] for s in segs[lead_idx : j + 1]]
            with ThreadPoolExecutor(max_workers=4) as pool:
                blobs = list(pool.map(_fetch_media_bytes, urls))
        except Exception:
            if attempt == 0:
                continue
            raise

        with _WHISPER_LOCK:
            with _CACHE_LOCK:
                if key in _AI_SUBS_CACHE:
                    return _AI_SUBS_CACHE[key]
            if cancel_check and cancel_check():
                raise ConnectionAbortedError("Subtitle request cancelled by client")
            prev_p = _AI_LAST_PROMPT.get((disk_target, "super"), "") if idx > 0 else ""
            min_keep = win_start if lead_idx < idx else 0.0
            with tempfile.TemporaryDirectory() as td:
                media = os.path.join(td, "slice.mp4")
                with open(media, "wb") as f:
                    for b in blobs:
                        f.write(b)
                wav = os.path.join(td, "a.wav")
                actual = _decode_to_wav(["-i", media], wav, cancel_check=cancel_check)
                cues, base_cues = _transcribe_wav_to_cues(wav, actual, td, dec_start, win_end, min_keep, prev_p)
            return _persist_same_and_final_window(
                key_prefix,
                hls_win_id,
                win_start,
                win_end,
                j >= len(segs) - 1,
                cues,
                base_cues,
            )

    raise RuntimeError("Could not transcribe this window")


def perform_desktop_self_update():
    """1-Click Desktop In-App Self-Updater: downloads PH-Explorer-Desktop.zip from GitHub Releases and updates core files safely."""
    if IS_ANDROID:
        raise RuntimeError("Use the Android APK in-app updater on mobile")
    rel = check_github_latest_release(force=True)
    if not rel.get("ok") or not rel.get("latest_tag"):
        raise RuntimeError(rel.get("error") or "Could not verify latest GitHub release")
    if not rel.get("update_available"):
        cur_tag = rel.get("latest_tag") or f"v{rel.get('current_version') or APP_VERSION}"
        return {
            "ok": True,
            "already_up_to_date": True,
            "latest_tag": cur_tag,
            "updated_to": rel.get("current_version") or APP_VERSION,
            "updated_files": [],
            "updated_count": 0,
            "restart_recommended": False,
        }
    tag = rel["latest_tag"]
    zip_url = f"https://github.com/{GITHUB_REPO}/releases/download/{urllib.parse.quote(tag)}/PH-Explorer-Desktop.zip"
    zip_bytes, _ = ka_fetch_bytes(
        zip_url,
        headers={"User-Agent": f"PH-Explorer/{APP_VERSION}", "Accept-Encoding": "identity"},
        timeout=45,
        retries=2,
    )
    with tempfile.TemporaryDirectory() as td:
        zpath = os.path.join(td, "update.zip")
        with open(zpath, "wb") as out_f:
            out_f.write(zip_bytes)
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
        with _CACHE_LOCK:
            _INDEX_HTML_CACHE.clear()
        need_restart = "server.py" in updated_files
        return {
            "ok": True,
            "already_up_to_date": len(updated_files) == 0,
            "latest_tag": tag or f"v{rel.get('latest_version') or APP_VERSION}",
            "updated_to": tag or rel.get("latest_version") or "latest",
            "updated_files": updated_files,
            "updated_count": len(updated_files),
            "restart_recommended": need_restart,
        }


def rewrite_m3u8_manifest(manifest_text, base_url, api_prefix):
    if "#EXTINF" in manifest_text:
        _register_hls_playlist_sequence(manifest_text, base_url)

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

# RAM LRU cache for pre-warmed & rolling N+1 look-ahead HLS .ts/.m4s segments
_HLS_SEG_CACHE = OrderedDict()  # url -> (ts, content_type, bytes_data)
_HLS_SEG_CACHE_BYTES = 0
_HLS_SEG_CACHE_MAX_BYTES = (28 if IS_ANDROID else 96) * 1024 * 1024
_HLS_SEG_SINGLE_MAX_BYTES = (12 if IS_ANDROID else 24) * 1024 * 1024
_HLS_SEG_CACHE_TTL = 600.0
_HLS_SEG_LOCK = threading.RLock()
_HLS_NEXT_SEG_MAP = OrderedDict()  # seg_url -> next_seg_url
_HLS_INFLIGHT = {}  # seg_url -> threading.Event
_HLS_LOOKAHEAD_POOL = ThreadPoolExecutor(max_workers=3)


def _register_hls_playlist_sequence(media_txt, base_url):
    segs = []
    map_m = re.search(r'#EXT-X-MAP:[^\n]*URI="([^"]+)"', media_txt)
    if map_m:
        segs.append(urllib.parse.urljoin(base_url, map_m.group(1)))
    for line in media_txt.splitlines():
        s = line.strip()
        if not s or s.startswith("#"):
            continue
        segs.append(urllib.parse.urljoin(base_url, s))
    if len(segs) < 2:
        return
    with _HLS_SEG_LOCK:
        for i in range(len(segs) - 1):
            _HLS_NEXT_SEG_MAP[segs[i]] = segs[i + 1]
            _HLS_NEXT_SEG_MAP.move_to_end(segs[i])
        while len(_HLS_NEXT_SEG_MAP) > 5000:
            _HLS_NEXT_SEG_MAP.popitem(last=False)


def _fetch_and_cache_hls_seg_coalesced(seg_url, timeout=10, retries=1):
    """Fetch a segment into _HLS_SEG_CACHE with in-flight coalescing so pre-warm, look-ahead, and player never duplicate-download."""
    hit = _hls_seg_cache_get(seg_url)
    if hit is not None:
        return hit
    wait_ev = None
    own_ev = None
    with _HLS_SEG_LOCK:
        ent = _HLS_SEG_CACHE.get(seg_url)
        if ent and (time.time() - ent[0] <= _HLS_SEG_CACHE_TTL):
            _HLS_SEG_CACHE.move_to_end(seg_url)
            return ent[1], ent[2]
        wait_ev = _HLS_INFLIGHT.get(seg_url)
        if wait_ev is None:
            own_ev = threading.Event()
            _HLS_INFLIGHT[seg_url] = own_ev
    if wait_ev is not None:
        wait_ev.wait(timeout=timeout)
        return _hls_seg_cache_get(seg_url)
    try:
        data, rhdrs = ka_fetch_bytes(
            seg_url,
            headers={"Referer": "https://www.pornhub.com/", "Accept-Encoding": "identity"},
            timeout=timeout,
            retries=retries,
        )
        ctype = (rhdrs.get("content-type") or "video/mp2t").lower()
        _hls_seg_cache_put(seg_url, ctype, data)
        return ctype, data
    finally:
        with _HLS_SEG_LOCK:
            ev = _HLS_INFLIGHT.pop(seg_url, None)
            if ev is not None:
                ev.set()


def _prefetch_one_hls_seg(seg_url):
    try:
        _fetch_and_cache_hls_seg_coalesced(seg_url, timeout=10, retries=1)
    except Exception:
        pass


def _schedule_hls_lookahead(cur_seg_url, depth=2):
    to_fetch = []
    with _HLS_SEG_LOCK:
        cur = cur_seg_url
        for _ in range(depth):
            nxt = _HLS_NEXT_SEG_MAP.get(cur)
            if not nxt:
                break
            cur = nxt
            if nxt not in _HLS_SEG_CACHE and nxt not in _HLS_INFLIGHT:
                to_fetch.append(nxt)
    for u in to_fetch:
        try:
            _HLS_LOOKAHEAD_POOL.submit(_prefetch_one_hls_seg, u)
        except Exception:
            pass


def _hls_seg_cache_get(url):
    global _HLS_SEG_CACHE_BYTES
    now = time.time()
    with _HLS_SEG_LOCK:
        ent = _HLS_SEG_CACHE.get(url)
        if not ent:
            return None
        ts, ctype, data = ent
        if now - ts > _HLS_SEG_CACHE_TTL:
            _HLS_SEG_CACHE.pop(url, None)
            _HLS_SEG_CACHE_BYTES = max(0, _HLS_SEG_CACHE_BYTES - len(data))
            return None
        _HLS_SEG_CACHE.move_to_end(url)
        return ctype, data


def _hls_seg_cache_put(url, ctype, data):
    global _HLS_SEG_CACHE_BYTES
    if not data or len(data) > _HLS_SEG_SINGLE_MAX_BYTES:
        return
    now = time.time()
    with _HLS_SEG_LOCK:
        old = _HLS_SEG_CACHE.pop(url, None)
        if old:
            _HLS_SEG_CACHE_BYTES = max(0, _HLS_SEG_CACHE_BYTES - len(old[2]))
        while _HLS_SEG_CACHE and (_HLS_SEG_CACHE_BYTES + len(data) > _HLS_SEG_CACHE_MAX_BYTES):
            _, evicted = _HLS_SEG_CACHE.popitem(last=False)
            _HLS_SEG_CACHE_BYTES = max(0, _HLS_SEG_CACHE_BYTES - len(evicted[2]))
        _HLS_SEG_CACHE[url] = (now, ctype or "video/mp2t", data)
        _HLS_SEG_CACHE_BYTES += len(data)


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


def _prewarm_hls_manifest(master_url, prewarm_segments=1, pref_q=0):
    try:
        mt = _fetch_m3u8_cached(master_url)
        media_txt = mt
        base_url = master_url
        if "#EXTINF" not in mt:
            child = _pick_hls_child_playlist_url(mt, master_url, pref_q or 1080)
            if child:
                media_txt = _fetch_m3u8_cached(child)
                base_url = child
        if prewarm_segments > 0 and media_txt:
            if "#EXTINF" in media_txt:
                _register_hls_playlist_sequence(media_txt, base_url)
            seg_urls = []
            # Also capture fMP4 init segment (#EXT-X-MAP:URI="...") if present
            map_m = re.search(r'#EXT-X-MAP:[^\n]*URI="([^"]+)"', media_txt)
            if map_m:
                seg_urls.append(urllib.parse.urljoin(base_url, map_m.group(1)))
            for line in media_txt.splitlines():
                s = line.strip()
                if not s or s.startswith("#"):
                    continue
                seg_urls.append(urllib.parse.urljoin(base_url, s))
                if len(seg_urls) >= prewarm_segments + (1 if map_m else 0):
                    break
            for su in seg_urls:
                try:
                    _fetch_and_cache_hls_seg_coalesced(su, timeout=10, retries=1)
                except Exception:
                    break
    except Exception:
        pass


def _prewarm_origin_tls():
    """Pre-warm a persistent TLS keep-alive socket to www.pornhub.com via a complete lightweight request."""
    try:
        ka_fetch_bytes("https://www.pornhub.com/robots.txt", timeout=6, retries=0)
    except Exception:
        pass


_ALLOWED_ORIGINS_RE = re.compile(r"^https?://(?:127\.0\.0\.1|localhost)(?::\d+)?$", re.I)


class AppHandler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    timeout = 30

    def _is_trusted_local_request(self):
        origin = (self.headers.get("Origin") or "").strip()
        if origin and not _ALLOWED_ORIGINS_RE.match(origin):
            return False
        sec_site = (self.headers.get("Sec-Fetch-Site") or "").strip().lower()
        if sec_site == "cross-site":
            return False
        return True

    def end_headers(self):
        origin = (self.headers.get("Origin") or "").strip()
        if origin and _ALLOWED_ORIGINS_RE.match(origin):
            self.send_header("Access-Control-Allow-Origin", origin)
            self.send_header("Vary", "Origin")
        elif not origin:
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
        clen = _safe_int(self.headers.get("Content-Length"), 0, 0, 4 * 1024 * 1024)
        if clen <= 0:
            return {}
        raw = self.rfile.read(clen).decode("utf-8", "ignore")
        return json.loads(raw) if raw else {}

    def handle_local_video_stream(self, filename, direct_path=None, max_readable_bytes=0):
        if direct_path:
            fpath = direct_path
        else:
            safe = os.path.basename(filename or "")
            fpath = os.path.join(DOWNLOADS_DIR, safe)
            if not safe:
                return self.send_json({"error": "Local file not found"}, status=404)
        if not os.path.isfile(fpath):
            return self.send_json({"error": "Local file not found"}, status=404)

        total = os.path.getsize(fpath)
        if max_readable_bytes and 0 < max_readable_bytes < total:
            total = max_readable_bytes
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
        local_mime = "video/mp2t" if _is_mpegts_file(fpath) else "video/mp4"
        try:
            self.send_response(status)
            self.send_header("Content-Type", local_mime)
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
                if self.command != "HEAD":
                    self.wfile.write(rewritten)
                return

            range_hdr = self.headers.get("Range")

            # Wait on any in-flight pre-warm / look-ahead download for this exact segment (eliminates duplicate Segment-0 download)
            if not range_hdr:
                inflight_ev = None
                with _HLS_SEG_LOCK:
                    inflight_ev = _HLS_INFLIGHT.get(target)
                if inflight_ev is not None:
                    inflight_ev.wait(timeout=10)

            # Instant RAM cache hit for pre-warmed & rolling N+1 look-ahead HLS segments (<1ms)
            cached_seg = _hls_seg_cache_get(target) if not range_hdr else None
            if cached_seg is not None:
                _schedule_hls_lookahead(target, 2)
                c_ctype, c_data = cached_seg
                self.send_response(200)
                self.send_header("Content-Type", c_ctype)
                self.send_header("Cache-Control", "public, max-age=600")
                self.send_header("X-Cache", "HIT")
                self.send_header("Content-Length", str(len(c_data)))
                self.end_headers()
                if self.command != "HEAD":
                    self.wfile.write(c_data)
                return

            # Kick off N+1 / N+2 rolling look-ahead immediately even on a cold segment!
            _schedule_hls_lookahead(target, 2)

            # If an OS HTTP/HTTPS proxy is active, stream through it so phncdn.com sees the same IP as pornhub.com
            px_op = _get_system_proxy_opener()
            if px_op is not None:
                px_hdrs = {
                    "User-Agent": USER_AGENT,
                    "Referer": "https://www.pornhub.com/",
                    "Accept-Encoding": "identity",
                }
                if range_hdr:
                    px_hdrs["Range"] = range_hdr
                px_req = urllib.request.Request(target, headers=px_hdrs)
                with px_op.open(px_req, timeout=16) as resp:
                    ctype = (resp.headers.get("Content-Type") or "video/mp2t").lower()
                    clen = resp.headers.get("Content-Length")
                    crange = resp.headers.get("Content-Range")
                    self.send_response(resp.status or 200)
                    self.send_header("Content-Type", ctype)
                    self.send_header("Cache-Control", "public, max-age=600")
                    if crange:
                        self.send_header("Content-Range", crange)
                    if clen:
                        self.send_header("Content-Length", clen)
                    else:
                        self.send_header("Connection", "close")
                        self.close_connection = True
                    self.end_headers()
                    if self.command == "HEAD":
                        return
                    while True:
                        chunk = resp.read(65536)
                        if not chunk:
                            break
                        self.wfile.write(chunk)
                return

            # Stream HLS .ts / .m4s media segments in 64 KB chunks directly off warm Keep-Alive sockets
            cur_url = target
            headers_sent = False
            for _hop in range(4):
                sp = urllib.parse.urlsplit(cur_url)
                scheme = (sp.scheme or "https").lower()
                host = sp.hostname or ""
                port = sp.port or (443 if scheme == "https" else 80)
                path_q = (sp.path or "/") + (f"?{sp.query}" if sp.query else "")

                last_exc = None
                redirect_to = None
                fresh_attempt = 0
                force_sys_dns = False
                tried_sys_dns_fallback = False
                for _iter in range(19):
                    conn, was_reused = _ka_checkout(scheme, host, port, 14, force_system_dns=force_sys_dns)
                    used_doh_conn = bool(getattr(conn, "_used_doh", False))
                    try:
                        seg_req_hdrs = {
                            "User-Agent": USER_AGENT,
                            "Referer": "https://www.pornhub.com/",
                            "Accept-Encoding": "identity",
                            "Connection": "keep-alive",
                        }
                        if range_hdr:
                            seg_req_hdrs["Range"] = range_hdr
                        conn.request("GET", path_q, headers=seg_req_hdrs)
                        resp = conn.getresponse()
                        status = resp.status
                        rhdrs = {k.lower(): v for k, v in resp.getheaders()}
                        if status == 408 and (was_reused or fresh_attempt < 2):
                            try:
                                conn.close()
                            except Exception:
                                pass
                            if not was_reused:
                                fresh_attempt += 1
                            continue
                        if (
                            status in (474, 403)
                            and used_doh_conn
                            and _is_phncdn_host(host)
                            and not tried_sys_dns_fallback
                        ):
                            resp.read()
                            conn.close()
                            tried_sys_dns_fallback = True
                            force_sys_dns = True
                            continue
                        if force_sys_dns and status < 400 and _is_phncdn_host(host):
                            _mark_cdn_prefer_system_dns(host)
                        if status in (301, 302, 303, 307, 308) and rhdrs.get("location"):
                            resp.read()
                            if "close" not in rhdrs.get("connection", "").lower() and not resp.will_close:
                                _ka_checkin(scheme, host, port, conn)
                            else:
                                conn.close()
                            nxt_u = urllib.parse.urljoin(cur_url, rhdrs["location"])
                            if not is_allowed_media_host(nxt_u):
                                return self.send_json({"error": "Disallowed redirect host"}, status=400)
                            redirect_to = nxt_u
                            last_exc = None
                            break
                        if status >= 400:
                            resp.read()
                            conn.close()
                            return self.send_json({"error": f"Upstream HTTP {status}"}, status=status)

                        ctype = (rhdrs.get("content-type") or "video/mp2t").lower()
                        clen = rhdrs.get("content-length")
                        crange = rhdrs.get("content-range")
                        self.send_response(status)
                        self.send_header("Content-Type", ctype)
                        self.send_header("Cache-Control", "public, max-age=600")
                        if crange:
                            self.send_header("Content-Range", crange)
                        if clen:
                            self.send_header("Content-Length", clen)
                        else:
                            self.send_header("Connection", "close")
                            self.close_connection = True
                        self.end_headers()
                        headers_sent = True

                        if self.command == "HEAD":
                            conn.close()
                            return

                        stream_completed = False
                        buf_chunks = []
                        buf_size = 0
                        try:
                            while True:
                                chunk = resp.read(65536)
                                if not chunk:
                                    stream_completed = True
                                    break
                                if not range_hdr and buf_size <= _HLS_SEG_SINGLE_MAX_BYTES:
                                    buf_chunks.append(chunk)
                                    buf_size += len(chunk)
                                self.wfile.write(chunk)
                        finally:
                            if not stream_completed:
                                self.close_connection = True
                            if stream_completed and not range_hdr and buf_chunks and buf_size <= _HLS_SEG_SINGLE_MAX_BYTES:
                                _hls_seg_cache_put(target, ctype, b"".join(buf_chunks))
                            if stream_completed and "close" not in rhdrs.get("connection", "").lower() and not resp.will_close:
                                _ka_checkin(scheme, host, port, conn)
                            else:
                                try:
                                    conn.close()
                                except Exception:
                                    pass
                        return
                    except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
                        self.close_connection = True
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
                        if headers_sent:
                            self.close_connection = True
                            return
                        if was_reused:
                            continue
                        if fresh_attempt >= 2:
                            break
                        fresh_attempt += 1
                        time.sleep(0.2 * fresh_attempt)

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
        headers_sent = False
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
                fresh_attempt = 0
                force_sys_dns = False
                tried_sys_dns_fallback = False
                for _iter in range(19):
                    conn, was_reused = _ka_checkout(scheme, host, port, 16, force_system_dns=force_sys_dns)
                    used_doh_conn = bool(getattr(conn, "_used_doh", False))
                    try:
                        conn.request("GET", path_q, headers=req_hdrs)
                        resp = conn.getresponse()
                        status = resp.status
                        rhdrs = {k.lower(): v for k, v in resp.getheaders()}
                        if status == 408 and (was_reused or fresh_attempt < 2):
                            try:
                                conn.close()
                            except Exception:
                                pass
                            if not was_reused:
                                fresh_attempt += 1
                            continue
                        if (
                            status in (474, 403)
                            and used_doh_conn
                            and _is_phncdn_host(host)
                            and not tried_sys_dns_fallback
                        ):
                            resp.read()
                            conn.close()
                            tried_sys_dns_fallback = True
                            force_sys_dns = True
                            continue
                        if force_sys_dns and status < 400 and _is_phncdn_host(host):
                            _mark_cdn_prefer_system_dns(host)
                        if status in (301, 302, 303, 307, 308) and rhdrs.get("location"):
                            resp.read()
                            if "close" not in rhdrs.get("connection", "").lower() and not resp.will_close:
                                _ka_checkin(scheme, host, port, conn)
                            else:
                                conn.close()
                            nxt_u = urllib.parse.urljoin(cur_url, rhdrs["location"])
                            if not is_allowed_media_host(nxt_u):
                                return self.send_json({"error": "Disallowed redirect host"}, status=400)
                            redirect_to = nxt_u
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
                        headers_sent = True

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
                            if not stream_completed:
                                self.close_connection = True
                            if stream_completed and "close" not in rhdrs.get("connection", "").lower() and not resp.will_close:
                                _ka_checkin(scheme, host, port, conn)
                            else:
                                try:
                                    conn.close()
                                except Exception:
                                    pass
                        return
                    except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
                        self.close_connection = True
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
                        if headers_sent:
                            self.close_connection = True
                            return
                        if was_reused:
                            continue
                        if fresh_attempt >= 2:
                            break
                        fresh_attempt += 1
                        time.sleep(0.2 * fresh_attempt)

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

            if remaining > 0:
                try:
                    os.remove(staged_path)
                except OSError:
                    pass
                return self.send_json({"error": "Upload interrupted before completion"}, status=400)

            probe = _probe_video_file(staged_path)
            probe["filename"] = orig_base
            probe["suggested_title"] = _clean_title_from_filename(orig_base)
            vk_str = _match_filename_viewkey(orig_base)
            if vk_str:
                probe["guessed_viewkey"] = vk_str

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
        if not self._is_trusted_local_request():
            return self.send_json({"error": "Cross-site POST request blocked"}, status=403)
        parsed = urllib.parse.urlsplit(self.path)
        path = parsed.path
        if path == "/api/library/upload_temp":
            return self.handle_library_upload_temp(urllib.parse.parse_qs(parsed.query))

        ctype_hdr = (self.headers.get("Content-Type") or "").lower()
        if ctype_hdr and "application/json" not in ctype_hdr:
            return self.send_json({"error": "Content-Type must be application/json"}, status=415)

        try:
            payload = self.read_json_body()
        except Exception as exc:
            return self.send_json({"error": f"Invalid JSON: {exc}"}, status=400)

        if path == "/api/downloads/start":
            try:
                job = start_turbo_download(payload)
                already = bool(job.pop("_already_exists", False)) if isinstance(job, dict) else False
                return self.send_json({"ok": True, "already_exists": already, "job": job})
            except Exception as exc:
                record_server_error(path, exc, 500)
                return self.send_json({"error": str(exc)}, status=500)

        if path == "/api/downloads/cancel":
            jid = str(payload.get("job_id") or "")
            return self.send_json(cancel_turbo_download(jid))

        if path == "/api/downloads/pause":
            jid = str(payload.get("job_id") or "")
            return self.send_json(pause_turbo_download(jid))

        if path == "/api/downloads/resume":
            jid = str(payload.get("job_id") or "")
            return self.send_json(resume_turbo_download(jid))

        if path == "/api/downloads/config":
            return self.send_json({"ok": True, "config": update_download_config(payload)})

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
                v_payload = payload.get("video") or payload.get("item") or {}
                res_col = toggle_collection_item(
                    payload.get("collection_id") or "favorites",
                    v_payload,
                )
                if res_col.get("added"):
                    try:
                        record_taste_signal("favorite", v_payload)
                    except Exception:
                        pass
                return self.send_json(res_col)
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/library/save_canvas_thumb":
            try:
                return self.send_json(save_library_canvas_thumb(payload))
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/ota/check":
            try:
                return self.send_json(check_and_apply_ota_hotpatch(force=bool(payload.get("force", False))))
            except Exception as exc:
                return self.send_json({"ok": False, "error": str(exc), "status": get_ota_status()}, status=500)

        if path == "/api/ota/toggle":
            try:
                return self.send_json(set_ota_enabled(bool(payload.get("enabled", True))))
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/ota/reset":
            try:
                return self.send_json(reset_local_ota_patches())
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/ota/admin/publish":
            try:
                return self.send_json(admin_publish_ota_hotpatch(payload))
            except PermissionError as exc:
                return self.send_json({"error": str(exc)}, status=403)
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=500)

        if path == "/api/recommendations/event":
            try:
                return self.send_json(
                    record_taste_signal(payload.get("event") or "", payload.get("data") or payload)
                )
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/recommendations/sync_local":
            try:
                return self.send_json(sync_local_history_to_taste(payload, force_rebuild=False))
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/recommendations/rebuild":
            try:
                return self.send_json(sync_local_history_to_taste(payload, force_rebuild=True))
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/recommendations/edit":
            try:
                return self.send_json(edit_taste_profile_data(payload))
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/recommendations/toggle":
            try:
                return self.send_json(set_personalization_enabled(bool(payload.get("enabled", True))))
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/recommendations/clear":
            try:
                return self.send_json(clear_recommendation_data())
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/recommendations/mute_term":
            try:
                return self.send_json(toggle_muted_taste_term(payload.get("term") or ""))
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/themes":
            try:
                return self.send_json(save_ui_themes_payload(payload))
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/following/toggle":
            try:
                return self.send_json(toggle_follow_creator(payload))
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/backup/import_server":
            try:
                return self.send_json(import_server_backup_data(payload))
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/backup/save_device_file":
            try:
                return self.send_json(save_backup_file_to_device(payload))
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=500)

        if path == "/api/net_config":
            try:
                cfg = set_net_config(payload)
                return self.send_json({
                    "ok": True,
                    "doh_enabled": bool(cfg.get("doh_enabled")),
                    "dpi_bypass": bool(cfg.get("dpi_bypass")),
                    "custom_proxy": str(cfg.get("custom_proxy") or ""),
                    "swr_enabled": bool(cfg.get("swr_feed_cache", True)),
                    "config": cfg,
                })
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=400)

        if path == "/api/self_update":
            try:
                res = perform_desktop_self_update()
                self.send_json(res)
                if res.get("restart_recommended") and not IS_ANDROID:
                    def _hot_restart_proc():
                        time.sleep(0.35)
                        _stop_local_dialogue_llm()
                        try:
                            self.server.shutdown()
                            self.server.server_close()
                        except Exception:
                            pass
                        try:
                            spawn_kw = {}
                            if os.name == "nt":
                                spawn_kw["creationflags"] = getattr(subprocess, "CREATE_NO_WINDOW", 0) | getattr(subprocess, "DETACHED_PROCESS", 0)
                            subprocess.Popen(
                                [sys.executable, os.path.join(BASE_DIR, "server.py")],
                                cwd=BASE_DIR,
                                stdin=subprocess.DEVNULL,
                                stdout=subprocess.DEVNULL,
                                stderr=subprocess.DEVNULL,
                                **spawn_kw,
                            )
                        except Exception:
                            pass
                        os._exit(0)
                    threading.Thread(target=_hot_restart_proc, daemon=True).start()
                return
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
            target_p = str(payload.get("path") or "").strip()
            return self.send_json(
                _cleanup_old_staging_files(force_all=not bool(target_p), target_path=target_p)
            )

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

                def _clean_shutdown():
                    _stop_local_dialogue_llm()
                    self.server.shutdown()

                threading.Thread(target=_clean_shutdown, daemon=True).start()
                return
            return self.send_json({"error": "Forbidden"}, status=403)

        return self.send_json({"error": "Not found"}, status=404)

    def do_GET(self):
        parsed = urllib.parse.urlsplit(self.path)
        path = parsed.path
        qs = urllib.parse.parse_qs(parsed.query)

        if path == "/api/health":
            ncfg = get_net_config()
            ota_st = get_ota_status()
            return self.send_json({
                "ok": True,
                "port": PORT,
                "version": APP_VERSION,
                "is_android": IS_ANDROID,
                "ai_available": ai_tools_ready(),
                "ai_modes": available_ai_modes(),
                "doh_enabled": bool(ncfg.get("doh_enabled")),
                "dpi_bypass": bool(ncfg.get("dpi_bypass")),
                "custom_proxy": str(ncfg.get("custom_proxy") or ""),
                "swr_enabled": bool(ncfg.get("swr_feed_cache", True)),
                "net_config": ncfg,
                "ota": ota_st,
            })

        if path == "/api/ota/status":
            return self.send_json(get_ota_status())

        if path == "/api/themes":
            return self.send_json(get_saved_ui_themes())

        if path == "/api/following":
            return self.send_json(list_followed_creators())

        if path == "/api/following/feed":
            creator_f = (qs.get("creator", [""])[0] or "").strip()
            sort_f = (qs.get("sort", ["newest"])[0] or "newest").strip()
            page_f = _safe_int(qs.get("page", ["1"])[0], 1, 1)
            force_ref = qs.get("refresh", ["0"])[0] == "1"
            try:
                return self.send_json(get_following_feed(creator_filter=creator_f, sort=sort_f, page=page_f, force_refresh=force_ref))
            except Exception as exc:
                record_server_error(path, exc, 502)
                return self.send_json({"error": str(exc)}, status=502)

        if path == "/api/backup/export_server":
            try:
                return self.send_json(export_server_backup_data())
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=500)

        if path == "/api/backup/download_latest":
            raw_b = _LAST_EXPORTED_BACKUP.get("bytes") or b""
            fname = _LAST_EXPORTED_BACKUP.get("filename") or "PH-Explorer-Backup.phebackup"
            if not raw_b:
                bkp = export_server_backup_data()
                raw_b = json.dumps(bkp, ensure_ascii=False, indent=2).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/octet-stream")
            self.send_header("Content-Disposition", f'attachment; filename="{fname}"')
            self.send_header("Content-Length", str(len(raw_b)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(raw_b)
            return

        if path == "/api/recommendations/profile":
            return self.send_json(get_taste_profile_status())

        if path == "/api/recommendations/full_data":
            return self.send_json(get_full_taste_data())

        if path == "/api/recommendations/shorties":
            raw_seen = (qs.get("seen", [""])[0] or "").split(",")
            cnt = _safe_int(qs.get("count", ["14"])[0], 14, 4)
            pref_q = _safe_int(qs.get("pref_q", ["0"])[0], 0, 0)
            try:
                return self.send_json(get_personalized_shorties(seen_ids=raw_seen, count=cnt, pref_q=pref_q))
            except Exception as exc:
                record_server_error(path, exc, 502)
                return self.send_json({"error": str(exc)}, status=502)

        if path == "/api/recommendations":
            page = _safe_int(qs.get("page", ["1"])[0], 1, 1)
            force_ref = qs.get("refresh", ["0"])[0] == "1"
            try:
                return self.send_json(get_personalized_recommendations(page=page, force_refresh=force_ref))
            except Exception as exc:
                record_server_error(path, exc, 502)
                return self.send_json({"error": str(exc)}, status=502)

        if path == "/api/preview":
            vid = (qs.get("id", [""])[0] or "").strip()
            force_ref = qs.get("refresh", ["0"])[0] == "1"
            prev_u = resolve_video_preview_url(vid, force_refresh=force_ref)
            if not prev_u:
                return self.send_json({"error": "No preview clip available"}, status=404)
            return self.handle_mp4_stream(prev_u)

        if path == "/api/net_config":
            ncfg = get_net_config()
            return self.send_json({
                "ok": True,
                "doh_enabled": bool(ncfg.get("doh_enabled")),
                "dpi_bypass": bool(ncfg.get("dpi_bypass")),
                "custom_proxy": str(ncfg.get("custom_proxy") or ""),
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
            force_ref = qs.get("refresh", ["0"])[0] == "1"
            try:
                return self.send_json(resolve_hd_thumbnails(raw_ids, force_refresh=force_ref))
            except Exception as exc:
                return self.send_json({"ok": False, "thumbs": {}, "error": str(exc)})

        if path == "/api/update_check":
            force = qs.get("force", ["0"])[0] == "1"
            return self.send_json(check_github_latest_release(force=force))

        if path == "/api/hottest":
            page = _safe_int(qs.get("page", ["1"])[0], 1, 1)
            cc = qs.get("cc", [""])[0]
            feed_style = (qs.get("feed_style", ["accurate"])[0] or "accurate").strip().lower()
            allow_swr = qs.get("swr", ["0"])[0] == "1"
            force_live = qs.get("live", ["0"])[0] == "1"
            try:
                return self.send_json(
                    get_hottest_videos(
                        page=page,
                        cc=cc,
                        allow_swr=allow_swr,
                        force_live=force_live,
                        feed_style=feed_style,
                    )
                )
            except Exception as exc:
                record_server_error(path, exc, 502)
                return self.send_json({"error": str(exc)}, status=502)

        if path == "/api/shorties":
            seen_raw = qs.get("seen", [""])[0]
            seen_ids = [s.strip() for s in seen_raw.split(",") if s.strip()] if seen_raw else []
            count = _safe_int(qs.get("count", ["10"])[0], 10, 4, 20)
            pref_q = _safe_int(qs.get("pref_q", ["0"])[0], 0, 0, 4320)
            try:
                return self.send_json(get_shorties_feed(seen_ids=seen_ids, count=count, pref_q=pref_q))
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
            pref_q = _safe_int(qs.get("pref_q", ["0"])[0], 0, 0, 4320)
            try:
                res = get_video_watch_details(vid, force_refresh=force_ref, pref_q=pref_q)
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
            comment_id = (qs.get("comment_id", [""])[0] or "").strip()
            popular = _safe_int(qs.get("popular", ["1"])[0], 1, 0, 1)
            page = _safe_int(qs.get("page", ["1"])[0], 1, 1)
            try:
                if comment_id:
                    return self.send_json(get_comment_replies(vkey, comment_id))
                return self.send_json(get_video_comments(vkey, popular=popular, page=page))
            except Exception as exc:
                return self.send_json({"error": str(exc)}, status=502)

        if path == "/api/subs/ph":
            vkey = qs.get("vkey", [""])[0]
            try:
                tl_ph = qs.get("tl", ["same"])[0]
                return self.send_json(get_ph_subtitles(vkey, target_lang=tl_ph))
            except Exception as exc:
                return self.send_json({"available": False, "cues": [], "error": str(exc)}, status=502)

        if path == "/api/subs/export_srt":
            vkey = qs.get("vkey", [""])[0]
            local_file = qs.get("file", [""])[0]
            model = qs.get("model", ["super"])[0]
            source = qs.get("source", ["auto"])[0]
            tl_srt = qs.get("tl", ["same"])[0]
            try:
                srt_txt, srt_name = export_subtitles_srt(vkey=vkey, local_file=local_file, model=model, source=source, target_lang=tl_srt)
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
            model = qs.get("model", ["super"])[0]
            tl_ai = qs.get("tl", ["same"])[0]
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
                        target_lang=tl_ai,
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
            want_heal = qs.get("heal", ["0"])[0] == "1"
            video_fn = os.path.basename(qs.get("video", [""])[0] or "")
            th_path = os.path.join(_thumbs_dir(), safe_th) if safe_th else ""
            if (not safe_th or not os.path.isfile(th_path)) and want_heal and video_fn:
                th_path = heal_local_thumb_for_video(video_fn)
            if not th_path or not os.path.isfile(th_path):
                return self.send_json({"error": "Local thumbnail not found"}, status=404)
            try:
                with open(th_path, "rb") as tf:
                    img = tf.read()
                ctype_img = "image/png" if img.startswith(b"\x89PNG") else ("image/webp" if b"WEBP" in img[:16] else "image/jpeg")
                self.send_response(200)
                self.send_header("Content-Type", ctype_img)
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

        if path == "/api/local_hls_m3u8":
            safe = os.path.basename(qs.get("file", [""])[0] or "")
            fpath = os.path.join(DOWNLOADS_DIR, safe) if safe else ""
            if not safe or not os.path.isfile(fpath):
                return self.send_json({"error": "Local file not found"}, status=404)
            dur_s = 0
            try:
                for ent in load_downloads_index():
                    if ent.get("filename") == safe:
                        dur_s = int(ent.get("duration_seconds") or _parse_duration_str_to_sec(ent.get("duration")) or 0)
                        break
            except Exception:
                pass
            m3u8_bytes = _build_local_mpegts_vod_m3u8(safe, fpath, dur_s).encode("utf-8")
            try:
                self.send_response(200)
                self.send_header("Content-Type", "application/vnd.apple.mpegurl")
                self.send_header("Cache-Control", "no-cache")
                self.send_header("Content-Length", str(len(m3u8_bytes)))
                self.end_headers()
                if self.command != "HEAD":
                    self.wfile.write(m3u8_bytes)
            except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
                pass
            return

        if path == "/api/local_part_video":
            jid = qs.get("job_id", [""])[0]
            with _DOWNLOAD_LOCK:
                job = _DOWNLOAD_JOBS.get(jid)
                p_path = job.get("_part_path") if job else ""
                f_path = job.get("_final_path") if job else ""
                contig_b = int(job.get("_contiguous_bytes") or 0) if job else 0
            has_final = bool(f_path and os.path.isfile(f_path))
            target_file = f_path if has_final else p_path
            if not target_file or not os.path.isfile(target_file):
                return self.send_json({"error": "Partial download file not ready"}, status=404)
            return self.handle_local_video_stream("", direct_path=target_file, max_readable_bytes=0 if has_final else contig_b)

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
            idx_path = _active_index_html_path()
            if os.path.isfile(idx_path):
                try:
                    st = os.stat(idx_path)
                    cache_key = f"{APP_VERSION}:{idx_path}:{st.st_mtime}:{st.st_size}"
                    with _CACHE_LOCK:
                        if _INDEX_HTML_CACHE.get("key") != cache_key or not _INDEX_HTML_CACHE.get("raw"):
                            raw_html = open(idx_path, "rb").read()
                            _INDEX_HTML_CACHE["key"] = cache_key
                            _INDEX_HTML_CACHE["raw"] = raw_html
                            _INDEX_HTML_CACHE["gz"] = gzip.compress(raw_html, compresslevel=5)
                            _INDEX_HTML_CACHE["etag"] = f'W/"{APP_VERSION}-{int(st.st_mtime)}-{len(raw_html)}"'
                        etag = _INDEX_HTML_CACHE["etag"]
                        gz_html = _INDEX_HTML_CACHE["gz"]
                        plain_html = _INDEX_HTML_CACHE["raw"]
                    if self.headers.get("If-None-Match") == etag:
                        self.send_response(304)
                        self.send_header("ETag", etag)
                        self.send_header("Cache-Control", "no-store, no-cache, must-revalidate, max-age=0")
                        self.end_headers()
                        return
                    use_gz = "gzip" in (self.headers.get("Accept-Encoding") or "").lower()
                    payload = gz_html if use_gz else plain_html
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
                or "/api/preview" in msg
                or "/api/thumb" in msg
                or "/api/local_thumb" in msg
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
    request_queue_size = 64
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
    global _HLS_SEG_CACHE_MAX_BYTES, _HLS_SEG_SINGLE_MAX_BYTES
    with _EMBEDDED_LOCK:
        if _EMBEDDED_SERVER is not None:
            return PORT
        IS_ANDROID = True
        _HLS_SEG_CACHE_MAX_BYTES = 28 * 1024 * 1024
        _HLS_SEG_SINGLE_MAX_BYTES = 12 * 1024 * 1024
        PORT = int(port)
        if data_dir:
            os.environ["PHE_DATA_DIR"] = str(data_dir)
            DATA_DIR = str(data_dir)
            DOWNLOADS_DIR = os.path.join(DATA_DIR, "Downloads")
            DOWNLOADS_INDEX_PATH = os.path.join(DOWNLOADS_DIR, "downloads_index.json")
            TOOLS_DIR = os.path.join(DATA_DIR, "tools")
        os.makedirs(DOWNLOADS_DIR, exist_ok=True)
        _restore_unfinished_downloads_on_boot()
        srv = ExclusiveThreadingHTTPServer(("127.0.0.1", PORT), AppHandler)
        t = threading.Thread(target=srv.serve_forever, name="PHExplorerServer", daemon=True)
        t.start()
        threading.Thread(target=_prewarm_origin_tls, daemon=True).start()
        threading.Thread(target=_boot_ota_check, daemon=True).start()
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
            headers={"Content-Type": "application/json", "Origin": f"http://127.0.0.1:{port}"},
            method="POST",
        )
        _LOOPBACK_NO_PROXY_OPENER.open(req, timeout=1.5).read()
        time.sleep(0.5)
    except Exception:
        pass
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as probe:
        probe.settimeout(0.3)
        if probe.connect_ex(("127.0.0.1", port)) != 0:
            return
    if os.name == "nt":
        try:
            proc_ns = subprocess.run(
                ["netstat", "-ano", "-p", "tcp"],
                text=True,
                timeout=4,
                **_quiet_subprocess_kwargs(),
            )
            out = proc_ns.stdout or ""
            my_pid = os.getpid()
            for line in out.splitlines():
                if f"127.0.0.1:{port}" in line and "LISTENING" in line:
                    pid = int(line.strip().split()[-1])
                    if pid != my_pid and pid > 0:
                        subprocess.run(
                            ["taskkill", "/PID", str(pid), "/T", "/F"],
                            timeout=4,
                            **_quiet_subprocess_kwargs(),
                        )
            time.sleep(0.4)
        except Exception:
            pass


def _disable_windows_console_quickedit():
    """Prevent accidental mouse clicks inside cmd.exe (Windows QuickEdit Mode) from freezing server stdout/stderr."""
    if os.name != "nt":
        return
    try:
        import ctypes
        kernel32 = ctypes.windll.kernel32
        h_in = kernel32.GetStdHandle(-10)  # STD_INPUT_HANDLE
        if h_in and h_in != -1:
            mode = ctypes.c_uint32()
            if kernel32.GetConsoleMode(h_in, ctypes.byref(mode)):
                # Clear ENABLE_QUICK_EDIT_MODE (0x0040), set ENABLE_EXTENDED_FLAGS (0x0080)
                new_mode = (mode.value & ~0x0040) | 0x0080
                kernel32.SetConsoleMode(h_in, new_mode)
    except Exception:
        pass


if __name__ == "__main__":
    os.chdir(BASE_DIR)
    _disable_windows_console_quickedit()
    _reclaim_local_port(PORT)
    _cleanup_old_staging_files()
    _restore_unfinished_downloads_on_boot()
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
    threading.Thread(target=_prewarm_origin_tls, daemon=True).start()
    threading.Thread(target=_boot_ota_check, daemon=True).start()
    if "--open-browser" in sys.argv:
        threading.Timer(0.15, lambda: webbrowser.open(url_str)).start()
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nShutting down.", flush=True)
    finally:
        _stop_local_dialogue_llm()
        server.server_close()
