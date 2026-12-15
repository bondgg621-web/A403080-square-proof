#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
LEAN=${1:-lean}
case "$LEAN" in /*) ;; *) LEAN=$(command -v "$LEAN");; esac
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$root/"*.lean "$root/build-order.txt" "$work/"
cd "$work"
v=$("$LEAN" --version); printf '%s\n' "$v"
[[ "$v" == *"version 4.19.0"* && "$v" == *"6caaee842e94"* ]]
export LEAN_PATH=.
while IFS= read -r module; do
  echo "BUILD $module"
  "$LEAN" -DwarningAsError=true -o "$module.olean" "$module.lean"
done < build-order.txt
