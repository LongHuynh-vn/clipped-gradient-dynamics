#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
py=${PYTHON:-python3}
"$py" -B code/threshold.py
if [ "${1:---full}" = "--full" ]; then
  tmp=$(mktemp -d)
  trap 'rm -f "$tmp/rotation.pdf"; rmdir "$tmp"' EXIT
  "$py" -B code/illustration.py "$tmp/rotation.pdf"
  if cmp -s rotation.pdf "$tmp/rotation.pdf"; then
    echo 'Figure reproduced byte for byte.'
  else
    echo 'Figure data checks passed. Rendering differs from the supplied PDF.'
  fi
fi
echo 'PASS'
