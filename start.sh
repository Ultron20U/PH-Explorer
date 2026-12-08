#!/usr/bin/env bash
set -e
cd "$(dirname "$0")"
URL="http://127.0.0.1:${PORT:-8765}"
echo "Starting PH-Explorer on $URL ..."
exec python3 server.py --open-browser
