#!/bin/sh
# Downloads the protocol release assets `protocol-release` pins, checks each one's SHA-256, and
# prints the directory they are in: PATH="$(scripts/protocol.sh):$PATH" puts the tactic's
# `cronch-lean4-translate` and `cronch-compose` on PATH. `cronch-protocol.tgz` is the npm package,
# whose reference node scripts/test.py runs.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
version=$(head -n 1 "$root/protocol-release")
dir="$root/.lake/protocol-$version"
mkdir -p "$dir"
base="https://github.com/cronch-ai/protocol/releases/download/v$version"
tail -n +2 "$root/protocol-release" | while read -r asset sha; do
  case "$asset" in
    cronch-protocol) file="$asset.tgz"; url="$base/$asset-$version.tgz" ;;
    *) file="$asset"; url="$base/$asset-$version-x86_64-linux" ;;
  esac
  [ -f "$dir/$file" ] && continue
  curl -fsSL -o "$dir/$file.part" "$url"
  echo "$sha  $dir/$file.part" | sha256sum -c - >&2
  chmod +x "$dir/$file.part"
  mv "$dir/$file.part" "$dir/$file"
done
echo "$dir"
