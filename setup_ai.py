#!/usr/bin/env python3
"""
One-step installer for optional Local Whisper AI Subtitles (v1.7.1).
Downloads:
  1. Standalone FFmpeg binary (via imageio-ffmpeg if system ffmpeg isn't installed)
  2. whisper.cpp binaries (OpenBLAS CPU or optional Vulkan GPU on Windows x64 / Linux x64)
  3. Quantized Whisper + Silero VAD models:
       - Lite Pack (~90 MB): Silero VAD + tiny.en (Fast) + base.en (Accurate)
       - Full Pack (~580 MB): Lite Pack + small.en (Ultra) + multilingual small (99-language + Translate)

Usage:
  python setup_ai.py            # Interactive tier prompt (or Full Pack if non-interactive)
  python setup_ai.py --lite     # Quick ~90 MB English pack
  python setup_ai.py --full     # Full ~580 MB Ultra + 99-language pack
  python setup_ai.py --vulkan   # Prefer Vulkan GPU binary on Windows x64 (AMD / NVIDIA / Intel)
"""

import json
import os
import platform
import shutil
import ssl
import subprocess
import sys
import tarfile
import urllib.request
import zipfile

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
TOOLS_DIR = os.path.join(BASE_DIR, "tools")
WHISPER_DIR = os.path.join(TOOLS_DIR, "whisper")
MODELS_DIR = os.path.join(TOOLS_DIR, "models")
SSL_CTX = ssl.create_default_context()

WHISPER_WIN_BLAS_URL = (
    "https://github.com/ggml-org/whisper.cpp/releases/download/b5907/whisper-blas-bin-x64.zip"
)
WHISPER_LINUX_X64_URL = (
    "https://github.com/ggml-org/whisper.cpp/releases/download/b5907/whisper-bin-ubuntu-x64.tar.gz"
)

LITE_MODELS = [
    (
        "ggml-silero-v5.1.2.bin",
        "https://huggingface.co/ggml-org/whisper-vad/resolve/main/ggml-silero-v5.1.2.bin",
        500_000,
    ),
    (
        "ggml-tiny.en-q5_1.bin",
        "https://huggingface.co/ggerganov/whisper.cpp/resolve/main/ggml-tiny.en-q5_1.bin",
        10_000_000,
    ),
    (
        "ggml-base.en-q5_1.bin",
        "https://huggingface.co/ggerganov/whisper.cpp/resolve/main/ggml-base.en-q5_1.bin",
        20_000_000,
    ),
]

EXTRA_FULL_MODELS = [
    (
        "ggml-small.en-q5_1.bin",
        "https://huggingface.co/ggerganov/whisper.cpp/resolve/main/ggml-small.en-q5_1.bin",
        100_000_000,
    ),
    (
        "ggml-small-q5_1.bin",
        "https://huggingface.co/ggerganov/whisper.cpp/resolve/main/ggml-small-q5_1.bin",
        100_000_000,
    ),
]


def _build_opener():
    px = urllib.request.getproxies() or {}
    handlers = [urllib.request.HTTPSHandler(context=SSL_CTX)]
    if px.get("http") or px.get("https"):
        handlers.insert(0, urllib.request.ProxyHandler(px))
    return urllib.request.build_opener(*handlers)


def _find_latest_vulkan_win_url():
    """Discover latest official ggml-org/whisper.cpp Vulkan x64 zip if available."""
    try:
        op = _build_opener()
        req = urllib.request.Request(
            "https://api.github.com/repos/ggml-org/whisper.cpp/releases/latest",
            headers={"User-Agent": "PH-Explorer-Setup", "Accept": "application/vnd.github+json"},
        )
        with op.open(req, timeout=10) as resp:
            rel = json.loads(resp.read().decode("utf-8", "ignore"))
        for asset in rel.get("assets") or []:
            name = str(asset.get("name") or "").lower()
            if "vulkan" in name and "x64" in name and name.endswith(".zip"):
                return str(asset.get("browser_download_url") or "")
    except Exception:
        pass
    return ""


def download_with_progress(url, dest_path, label):
    tmp_path = dest_path + ".part"
    opener = _build_opener()
    print(f"Downloading {label} ...")
    for attempt in range(8):
        done = os.path.getsize(tmp_path) if os.path.isfile(tmp_path) else 0
        headers = {"User-Agent": "Mozilla/5.0"}
        if done > 0:
            headers["Range"] = f"bytes={done}-"
        try:
            req = urllib.request.Request(url, headers=headers)
            with opener.open(req, timeout=60) as resp:
                is_partial = resp.status == 206
                if not is_partial:
                    done = 0
                clen = int(resp.headers.get("Content-Length") or 0)
                total = (done + clen) if clen > 0 else 0
                mode = "ab" if is_partial else "wb"
                last_pct_logged = -5
                with open(tmp_path, mode) as out:
                    while True:
                        chunk = resp.read(512 * 1024)
                        if not chunk:
                            break
                        out.write(chunk)
                        done += len(chunk)
                        if total > 0:
                            pct = min(100.0, done * 100.0 / total)
                            if int(pct) >= last_pct_logged + 5 or done >= total:
                                last_pct_logged = int(pct)
                                mb = done / (1024 * 1024)
                                tot_mb = total / (1024 * 1024)
                                sys.stdout.write(f"\r  {mb:5.1f} / {tot_mb:5.1f} MB ({pct:5.1f}%)")
                                sys.stdout.flush()
            if total > 0:
                sys.stdout.write("\n")
            os.replace(tmp_path, dest_path)
            return
        except Exception as exc:
            if attempt >= 7:
                raise
            print(f"\n  [Retry {attempt + 1}/7 after connection drop: {exc}]")


def setup_ffmpeg():
    is_win = os.name == "nt"
    local_ff = os.path.join(TOOLS_DIR, "ffmpeg.exe" if is_win else "ffmpeg")
    if os.path.isfile(local_ff):
        print(f"[OK] FFmpeg already present: {local_ff}")
        return
    sys_ff = shutil.which("ffmpeg")
    if sys_ff:
        print(f"[OK] System FFmpeg detected: {sys_ff}")
        return

    print("Installing standalone FFmpeg via imageio-ffmpeg ...")
    subprocess.check_call([sys.executable, "-m", "pip", "install", "--quiet", "imageio-ffmpeg"])
    import imageio_ffmpeg  # type: ignore

    src = imageio_ffmpeg.get_ffmpeg_exe()
    shutil.copy2(src, local_ff)
    if not is_win:
        os.chmod(local_ff, 0o755)
    print(f"[OK] FFmpeg installed to {local_ff}")


def setup_whisper_cli(prefer_vulkan=False):
    is_win = os.name == "nt"
    local_cli = os.path.join(WHISPER_DIR, "whisper-cli.exe" if is_win else "whisper-cli")
    if os.path.isfile(local_cli) and not prefer_vulkan:
        print(f"[OK] whisper-cli already present: {local_cli}")
        return
    sys_cli = shutil.which("whisper-cli")
    if sys_cli and not prefer_vulkan:
        print(f"[OK] System whisper-cli detected: {sys_cli}")
        return

    arch = platform.machine().lower()
    sys_name = platform.system().lower()

    if is_win and arch in ("amd64", "x86_64"):
        win_url = WHISPER_WIN_BLAS_URL
        win_label = "whisper.cpp Windows OpenBLAS CPU x64"
        if prefer_vulkan:
            vk_url = _find_latest_vulkan_win_url()
            if vk_url:
                win_url = vk_url
                win_label = "whisper.cpp Windows Vulkan GPU x64"
            else:
                print("[i] Vulkan release asset not listed; installing OpenBLAS x64 build.")
        zip_path = os.path.join(TOOLS_DIR, "whisper-win-x64.zip")
        download_with_progress(win_url, zip_path, win_label)
        with zipfile.ZipFile(zip_path, "r") as zf:
            for member in zf.namelist():
                fname = os.path.basename(member)
                if fname.lower().endswith((".exe", ".dll")):
                    with zf.open(member) as src, open(os.path.join(WHISPER_DIR, fname), "wb") as dst:
                        shutil.copyfileobj(src, dst)
        os.remove(zip_path)
        print(f"[OK] whisper-cli installed to {local_cli}")
    elif sys_name == "linux" and arch in ("amd64", "x86_64"):
        tar_path = os.path.join(TOOLS_DIR, "whisper-linux-x64.tar.gz")
        download_with_progress(WHISPER_LINUX_X64_URL, tar_path, "whisper.cpp Linux x64")
        with tarfile.open(tar_path, "r:gz") as tf:
            for member in tf.getmembers():
                if member.isfile():
                    fname = os.path.basename(member.name)
                    dest = os.path.join(WHISPER_DIR, fname)
                    src = tf.extractfile(member)
                    if src:
                        with src, open(dest, "wb") as dst:
                            shutil.copyfileobj(src, dst)
                        if "whisper" in fname or fname.endswith(".so"):
                            os.chmod(dest, 0o755)
        os.remove(tar_path)
        print(f"[OK] whisper-cli installed to {local_cli}")
    else:
        print(
            "[!] Prebuilt whisper.cpp auto-download is for Windows/Linux x64.\n"
            "    On macOS, run:  brew install whisper-cpp ffmpeg\n"
            "    (The server automatically detects system-installed whisper-cli & ffmpeg.)"
        )


def setup_models(full_pack=True):
    selected = list(LITE_MODELS) + (list(EXTRA_FULL_MODELS) if full_pack else [])
    for fname, url, min_bytes in selected:
        dest = os.path.join(MODELS_DIR, fname)
        if os.path.isfile(dest) and os.path.getsize(dest) > min_bytes:
            mb = os.path.getsize(dest) / (1024 * 1024)
            print(f"[OK] Model already present: {fname} ({mb:.1f} MB)")
            continue
        download_with_progress(url, dest, fname)
        print(f"[OK] Model ready: {fname}")


def main():
    args = {a.lower() for a in sys.argv[1:]}
    prefer_vulkan = "--vulkan" in args or "--gpu" in args
    if "--lite" in args:
        full_pack = False
    elif "--full" in args or "--all" in args:
        full_pack = True
    elif sys.stdin and sys.stdin.isatty():
        print("=== PH-Explorer Local Whisper AI Subtitles Setup (v1.7.1) ===")
        print("  [1] Recommended Fast English Pack (~90 MB — tiny.en + base.en + Silero VAD)")
        print("  [2] Full Ultra + 99-Language Pack (~580 MB — adds small.en + multi/translate)")
        choice = input("Choose model pack [1/2, default=2]: ").strip()
        full_pack = choice != "1"
        if os.name == "nt" and not prefer_vulkan:
            gpu_ans = input("Enable experimental Vulkan GPU acceleration (AMD/NVIDIA/Intel)? [y/N]: ").strip().lower()
            prefer_vulkan = gpu_ans in ("y", "yes")
        print()
    else:
        full_pack = True

    os.makedirs(WHISPER_DIR, exist_ok=True)
    os.makedirs(MODELS_DIR, exist_ok=True)
    setup_ffmpeg()
    setup_whisper_cli(prefer_vulkan=prefer_vulkan)
    setup_models(full_pack=full_pack)
    print("\nAll set! Click 'CC' in the PH-Explorer video player to enable AI subtitles.")


if __name__ == "__main__":
    main()
