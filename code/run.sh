#!/bin/sh
set -eu
cd "$(dirname "$0")/.."

export PYTHONDONTWRITEBYTECODE=1
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-1}
export OPENBLAS_NUM_THREADS=${OPENBLAS_NUM_THREADS:-1}
export VECLIB_MAXIMUM_THREADS=${VECLIB_MAXIMUM_THREADS:-1}
export MKL_NUM_THREADS=${MKL_NUM_THREADS:-1}
export SOURCE_DATE_EPOCH=${SOURCE_DATE_EPOCH:-1766448000}

py=""
if [ -n "${PYTHON:-}" ]; then
  py=$PYTHON
else
  for p in python3 /usr/local/bin/python3.13 /opt/homebrew/bin/python3; do
    if command -v "$p" >/dev/null 2>&1 \
        && "$p" -B -c 'import numpy, sympy, mpmath, scipy, matplotlib' >/dev/null 2>&1; then
      py=$(command -v "$p")
      break
    fi
  done
  [ -n "$py" ] || py=python3
fi

"$py" -B code/threshold.py
"$py" -B code/check_lean_map.py . main.tex
"$py" -B -W error code/check_constants.py

if [ "${1:---full}" = "--full" ]; then
  for name in plane_bound transport orbits planar; do
    "$py" -B -W error "code/check_${name}.py"
  done

  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT

  "$py" -B code/illustration.py "$tmp/rotation.pdf"
  if cmp -s rotation.pdf "$tmp/rotation.pdf"; then
    echo 'rotation.pdf reproduced byte for byte.'
  else
    echo 'rotation.pdf data checks passed. Rendering differs from the supplied PDF.'
  fi

  "$py" -B code/make_mechanism.py "$tmp/mechanism.pdf"
  if cmp -s mechanism.pdf "$tmp/mechanism.pdf"; then
    echo 'mechanism.pdf reproduced byte for byte.'
  else
    echo 'mechanism.pdf data checks passed. Rendering differs from the supplied PDF.'
  fi
fi

echo 'PASS'
