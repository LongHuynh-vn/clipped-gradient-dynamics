#!/bin/sh
set -eu
cd "$(dirname "$0")"
case "$#:${1:-}" in
  0:) exec ./code/run.sh --algebra ;;
  1:--full) exec ./code/run.sh --full ;;
  *) echo "Usage: ./verify.sh [--full]" >&2; exit 2 ;;
esac
