### PH-Explorer v1.7.1 — YouTube-Style Card Menu, HD Thumbnails, Favorites, DoH Bypass & Major Stability Overhaul

#### 📱 Download Native Android Edition
- Tap **`PH-Explorer-Android.apk`** below on your Android phone or tablet (Android 8.0+) to install or update cleanly in-place!

#### 💻 Download Desktop Edition (Windows / macOS / Linux)
- Download **`PH-Explorer-Desktop.zip`** below, extract it, and run `start_server.bat` (Windows) or `./start.sh` (macOS / Linux).

---

#### ✨ New Features in v1.7.1
- **YouTube-Style Video Card Quick Menu (`⋮` & Mobile Long-Press) + Swipe-to-Preview**:
  - Tap the **`⋮`** menu on any video card (or **long-press** a card on mobile) to **Turbo Download**, **Save to Watch Later**, **Add to Favorites / Custom Shelf**, **View Uploader Profile**, or **Copy Video Link** without opening the video!
  - On mobile touch screens, **swipe horizontally** across any card thumbnail to play and scrub its video preview live with a progress bar.
- **Crystal-Clear HD Card Thumbnails & Configurable Touch Haptics**:
  - Automatically upgrades blurry `320x180` listing thumbnails to crisp signed HD posters as cards scroll into view (configurable in Settings).
  - Touch haptic vibration on hold-for-`2x` speed & long-press menus is now **off by default** and freely toggleable in **Explorer Settings**!
- **Favorites, Watch Later & Custom Collections**:
  - Persistent disk-backed shelves (`Downloads/collections.json`) with 1-click **`♥`** card buttons, custom shelves, and **Turbo DL Shelf** batch queueing.
- **DNS-over-HTTPS (DoH) ISP Bypass & Instant Cold-Boot Feed (SWR)**:
  - Optional encrypted `1.1.1.1` / `8.8.8.8` DoH resolver in **Settings -> Network** bypasses ISP DNS blocks without a VPN, paired with Stale-While-Revalidate disk snapshots for instant startup.
- **Universal Smart Resume, `0ms` Sprite-Sheet Timeline Scrubbing & `.SRT` Export**:
  - Automatically resumes playback across both online streams and offline MP4s (with a `"Start Over"` toast button), renders instant `0ms` timeline hover previews from Pornhub sprite sheets, adds double-tap `-10s / +10s` ripple indicators, and exports `.SRT` subtitle files.
- **1-Click In-App Self-Updater, `Ctrl+K` Command Palette & Mobile Bottom Tab Bar**:
  - Update future releases in 1 click right inside the Update popup on both Desktop and Android, jump anywhere with **`Ctrl+K`**, and navigate comfortably one-handed on phones with the new bottom tab bar.
- **MDM Batch Folder Scanner & Resumable Download Queue**:
  - Scan and batch-import entire local video folders in one pass, and resume interrupted `.part` Turbo Downloads automatically without restarting from `0%`.
- **Support Chat & Console Upgrades**:
  - Added 1-click **Copy** buttons on every chat message, optional 1-click anonymous diagnostics attachment, live Official Broadcast Notices **with image attachments & click-to-zoom lightbox**, incremental zero-flicker message polling, and delegated **Support Agent** role support.

#### 🛡️ Bug Fixes & Security Hardening (26 Fixes Across `SEC1`–`SEC5`)
- Locked down the local HTTP server strictly to `/`, `/index.html`, `/favicon.ico`, `/assets/*`, and `/api/*` (`BaseHTTPRequestHandler`) with localhost-restricted CORS.
- Eliminated `WinError 10053` / `BrokenPipeError` terminal tracebacks when scrubbing or switching videos, and pooled `/api/stream` connections for smoother scrubbing & previews.
- Fixed duplicate Turbo Download checks, RFC 9110 suffix byte-ranges for local videos, orphaned browser upload staging cleanup, AI subtitle subprocess cancellation on seek (`<200ms`), Stealth Mode 2.0 (PIN lock, dynamic favicon, embed audio kill, PiP exit, Android `FLAG_SECURE` Recents privacy toggle), and dynamic Android screen wake-lock.
