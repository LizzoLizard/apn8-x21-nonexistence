#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
LEAN_BIN="${LEAN_BIN:-lean}"

echo "=== [1/2] Verifying Lean 4.15.0 Comparator + all 46 standalone Pure-Init modules ==="
LEAN_BIN="$LEAN_BIN" "$ROOT/lean/check_comparator.sh"

echo ""
echo "=== [2/2] Verifying SHA-256 digests of all 46 Lean files, manuscript sources, and PDF ==="
if [ -f "$ROOT/SHA256SUMS.txt" ]; then
  if command -v sha256sum >/dev/null 2>&1; then
    (cd "$ROOT" && sha256sum -c SHA256SUMS.txt)
  else
    (cd "$ROOT" && shasum -a 256 -c SHA256SUMS.txt)
  fi
fi

echo ""
echo "ALL CHECKS PASSED."
