#!/usr/bin/env bash
# Prepare a checkout: Lean, a built Mathlib and Python tools. Safe to rerun.
# Mathlib and Python are kept in ~/.cache/solved-conjectures, so later worktrees start in seconds.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/env.sh
cache="${XDG_CACHE_HOME:-$HOME/.cache}/solved-conjectures"
mkdir -p "$cache"

# Copy-on-write where the file system supports it, so copies take almost no disk space.
clone() {
  if [ "$(uname)" = Darwin ]; then cp -Rpc "$1" "$2"; else cp -a --reflink=auto "$1" "$2"; fi
}

if ! command -v elan >/dev/null; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh |
    sh -s -- -y --no-modify-path --default-toolchain none
fi

if [ ! -x "$cache/venv/bin/python" ]; then
  python3 -m venv "$cache/venv"
fi
if ! cmp -s scripts/requirements.txt "$cache/requirements.txt"; then
  "$cache/venv/bin/python" -m pip install -q --disable-pip-version-check -r scripts/requirements.txt
  cp scripts/requirements.txt "$cache/requirements.txt"
fi

key="$(cat lean/lean-toolchain lean/lake-manifest.json | git hash-object --stdin | cut -c1-16)"
shared="$cache/packages-$key"
if [ ! -d lean/.lake/packages ]; then
  mkdir -p lean/.lake
  if [ -d "$shared" ]; then
    partial="lean/.lake/packages.partial.$$"
    clone "$shared" "$partial"
    mv "$partial" lean/.lake/packages
  fi
fi
if [ ! -d "$shared" ]; then
  (cd lean && lake exe cache get)
  partial="$shared.partial.$$"
  clone lean/.lake/packages "$partial"
  if [ -d "$shared" ]; then rm -rf "$partial"; else mv "$partial" "$shared"; fi
fi
echo "Ready. Run '. scripts/env.sh' in each new shell to use lean, lake and python."
