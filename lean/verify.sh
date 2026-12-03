#!/usr/bin/env bash
set -eu
src=$(cd "$(dirname "$0")" && pwd)
: "${MATHLIB_DIR:?Set MATHLIB_DIR to an existing mathlib v4.33.1 checkout with its cache}"
cd "$MATHLIB_DIR"
test "$(git rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
lake --no-cache env bash -eu -c 'export LEAN_PATH="$2:$LEAN_PATH"; for m in ${@:3}; do lean -R "$1" -o "$2/$m.olean" "$1/$m.lean"; done' bash "$src" "$tmp" SymmetrizationLowerBound TourBalance RepairLayers
