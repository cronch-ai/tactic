#!/bin/sh
# Downloads the protocol's cronch-lean4-translate at the release `protocol-release` pins, checks
# its SHA-256, and prints the directory it is in: PATH="$(scripts/translator.sh):$PATH".
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
read -r version sha < "$root/protocol-release"
dir="$root/.lake/protocol-$version"
bin="$dir/cronch-lean4-translate"
if [ ! -x "$bin" ]; then
  mkdir -p "$dir"
  curl -fsSL -o "$bin.part" \
    "https://github.com/cronch-ai/protocol/releases/download/v$version/cronch-lean4-translate-$version-x86_64-linux"
  echo "$sha  $bin.part" | sha256sum -c - >&2
  chmod +x "$bin.part"
  mv "$bin.part" "$bin"
fi
echo "$dir"
