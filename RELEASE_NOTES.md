### PH-Explorer v1.8.0 — Vertical Shorties Theater, Anti-DPI Network Shield, Mini-Player, Queue & Speed Overhaul

#### Download Native Android Edition
- Tap **`PH-Explorer-Android.apk`** below on your Android phone or tablet (Android 8.0+) to install or update cleanly in-place!

#### Download Desktop Edition (Windows / macOS / Linux)
- Download **`PH-Explorer-Desktop.zip`** below, extract it, and run `start_server.bat` (Windows) or `./start.sh` (macOS / Linux).

---

#### New Features in v1.8.0
- **Vertical Shorties Theater (Instant Pre-Warmed Playback)**:
  - Browse Pornhub Shorties in a sleek, responsive vertical theater with server-side HLS manifest + first-segment RAM pre-warming for near-instant `<50ms` start times.
  - Includes **Click-to-Switch Quality** on every Shortie (strictly respecting your global Preferred Video Quality by default), tuned **PC mouse-wheel snap scrolling**, keyboard arrow navigation, auto-advance toggle, double-tap Favorites, and 1-click Turbo Download.
- **Built-In Anti-DPI Network Shield + DoH ISP Bypass (`$0` / Zero-VPN)**:
  - New **Shield** toggle in the top-right corner combines encrypted `1.1.1.1` / `8.8.8.8` **DNS-over-HTTPS (DoH)** with pure-stdlib **TLS `ClientHello` SNI record & packet fragmentation** to bypass both ISP DNS poisoning and ISP Deep Packet Inspection (DPI) blocks at **100% full native download speed** without needing a slow VPN.
  - Added optional **Custom HTTP/HTTPS Proxy** configuration in **Settings -> Network** (on both Desktop and Android) for hard country IP geo-blocks.
- **Floating Mini-Player, Up Next Play Queue & Continue Watching Shelf**:
  - **Floating Mini-Player:** Keep your video playing in a compact corner player while browsing feeds, searching, or checking collections.
  - **Up Next Queue:** Queue videos with *Play Next* or *Add to Queue* directly from any card's `⋮` / long-press menu.
  - **Continue Watching Bar:** Instant horizontal resume shelf at the top of Home with live progress bars and fallback poster recovery (freely toggleable in **Explorer Settings**).
- **Crash-Safe Auto-Resuming Turbo Downloader, Speed Cap & Parallel HLS Engine**:
  - Closing or restarting the app mid-download now **automatically detects and restores unfinished downloads** from disk (`unfinished_downloads.json` + `.part` chunks) so progress is never orphaned.
  - Upgraded HLS fallback downloader to an **8-worker parallel segment engine**, added an optional live **Download Bandwidth Speed Cap** (MB/s), and added zero-FFmpeg local MPEG-TS offline playback on Android.
- **Time-Period Search Filters, Editable Sleep Timer & Sleek Minimalist Scrollbars**:
  - Filter global Pornhub searches by **All Time**, **Today**, **This Week**, **This Month**, or **This Year**.
  - Added an editable **Sleep Timer** in Settings (off by default, custom minute input) that gently pauses playback when time expires.
  - Redesigned scrollbars across the entire app into a sleek, ultra-clean dark pill and retired legacy PH-Classic clutter for a unified neutral charcoal aesthetic.

#### Bug Fixes & Stability Hardening (50+ Fixes Across `SEC1`–`SEC5`)
- **Fixed Android `HTTP 474` / `403` CDN Download Errors with DoH Enabled:** Added smart `*.phncdn.com` carrier Geo-DNS fallback, watch-session cookie/Referer binding, mid-download expired-token URL auto-healing, and automatic MP4-to-HLS download fallback.
- **Fixed Tab-Switch False "Connection Cut Off" Banner:** Switching away from Home and returning no longer aborts or misreports background SWR refreshes as connection failures.
- **Fixed Exact-Word, Hyphen & Underscore Search / MDM Matching Bugs:** Searching exact words like `"freeze"` or matching filenames containing `-` and `_` in Library Manager (MDM) now normalizes punctuation and performs smart prefix/HTML fallback so valid matches are never missed.
- **Fixed `#*T0*#` Comment Timestamps & `2`-Reply Truncation:** Pornhub's `#*T0*#` / `#*T1*#` timestamp tokens now render cleanly as clickable `0:00` seek links, and comment threads with more than 2 replies now include a working **Load more replies** expander.
- **Eliminated Slow-Connection Request Storms:** Deduplicated in-flight `/api/hd_thumbs` batches, capped background prefetch retries, surfaced real Shorties timeout diagnostics, and hardened Chaquopy Android RAM cache limits.
