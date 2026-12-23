#!/bin/bash
# Build one spin block's modules, one at a time, timing each, and print the axioms of its statements.
# usage: gen/build_block.sh <CERTROOT> <block>   (modules in CERTROOT/Cert/<block>, oleans in CERTROOT/build)
set -euo pipefail
cd "$(dirname "$0")/.."
R="$1"; S="$2"; D="$R/Cert/$S"; OUT="$R/build"
[ -d "$D" ] || { echo "no such block: $D"; exit 1; }
lake build PDCert >/dev/null
export LEAN_PATH="$(lake env printenv LEAN_PATH):$OUT"
mkdir -p "$OUT/Cert/$S"
cnt() { (ls "$D"/$1[0-9]*.lean 2>/dev/null || true) | wc -l; }
K=$(cnt C); KB=$(cnt BC); G=$( (ls "$D"/NPE[0-9]*.lean 2>/dev/null || true) | wc -l)
mods="V"
for ((k=0; k<K; k++)); do mods="$mods D$k"; done
for ((k=0; k<K; k++)); do mods="$mods C$k"; done
mods="$mods All LV"
for ((k=0; k<K; k++)); do mods="$mods L$k"; done
for ((k=0; k<K; k++)); do mods="$mods K$k"; done
mods="$mods Link BV"
for ((k=0; k<KB; k++)); do mods="$mods BD$k"; done
for ((k=0; k<KB; k++)); do mods="$mods BC$k"; done
mods="$mods BAll"
if [ -f "$D/NAll.lean" ]; then
  NSc=$(cnt NS); NKc=$(cnt NK)
  mods="$mods NV NData"
  for ((c=0; c<NSc; c++)); do mods="$mods NS$c"; done
  for ((c=0; c<NSc; c++)); do mods="$mods NT$c"; done
  mods="$mods NCh"
  for ((g=0; g<NKc; g++)); do mods="$mods NK$g"; done
  mods="$mods NAll"
elif [ -f "$D/NZAll.lean" ]; then
  mods="$mods NZData"
  for f in $(ls "$D"/NZC*.lean | sed 's|.*/||; s|\.lean||' | sort -t C -k2 -n); do mods="$mods $f"; done
  mods="$mods NZAll"
elif [ -f "$D/NPAll.lean" ]; then
  mods="$mods NPData"
  for ((g=0; g<G; g++)); do
    mods="$mods NPE$g"
    for f in $(ls "$D"/NPG${g}P*.lean | sed 's|.*/||; s|\.lean||' | sort -t P -k3 -n); do mods="$mods $f"; done
    mods="$mods NPG$g"
  done
  mods="$mods NPAll"
fi
for m in $mods; do
  t0=$(date +%s.%N)
  out=$(/usr/bin/time -f "%M" lean --root="$R" -o "$OUT/Cert/$S/$m.olean" "$D/$m.lean" 2>&1) || { echo "$out" | tail -30; echo "FAILED: $D/$m.lean"; exit 1; }
  t1=$(date +%s.%N)
  printf "%-8s %7.1fs %6d MB\n" "$m" "$(echo "$t1 - $t0" | bc)" "$(( $(echo "$out" | tail -1) / 1024 ))"
  case "$m" in All|Link|BAll|NAll|NPAll|NZAll) echo "$out" | grep -E "axioms" || true ;; esac
done
echo "built $S"
