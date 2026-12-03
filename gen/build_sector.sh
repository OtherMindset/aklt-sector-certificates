#!/bin/bash
# Build one sector's certificate and link, one module at a time, and print the axioms of its theorems.
# usage: gen/build_sector.sh <sector>      e.g.  gen/build_sector.sh e83s
# Needs the toolchain in lean-toolchain (elan picks it up). The largest sectors need about 4.3 GB of
# memory for a single module; modules are built one after another to stay within that.
set -euo pipefail
cd "$(dirname "$0")/.."
S="$1"; D="Cert/$S"; OUT="build"
[ -d "$D" ] || { echo "no such sector: $D"; exit 1; }
lake build PDCert
export LEAN_PATH="$(lake env printenv LEAN_PATH):$PWD/$OUT"
mkdir -p "$OUT/Cert/$S"
K=$(ls "$D"/C*.lean | wc -l)
mods="V"
for ((k=0; k<K; k++)); do mods="$mods D$k"; done
for ((k=0; k<K; k++)); do mods="$mods C$k"; done
mods="$mods All LV"
for ((k=0; k<K; k++)); do mods="$mods L$k"; done
for ((k=0; k<K; k++)); do mods="$mods K$k"; done
mods="$mods Link"
for m in $mods; do
  out=$(lean -o "$OUT/Cert/$S/$m.olean" "$D/$m.lean" 2>&1) || { echo "$out"; echo "FAILED: $D/$m.lean"; exit 1; }
  case "$m" in All|Link) echo "$out" | grep -E "axioms" || true ;; esac
done
echo "built $S ($K chunks)"
