#!/usr/bin/env bash
# TLA+ in; checked Lean module and C out.
#   run.sh SPEC.tla SPEC.cfg [tlac flags]
# C is only emitted from a module that Lean has accepted.
set -euo pipefail
cd_root="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
[ $# -ge 2 ] || { echo "usage: run.sh SPEC.tla SPEC.cfg [--invariant A,B] [--strengthen A,B] [--limit N]" >&2; exit 64; }
tla="$(realpath "$1")"; cfg="$(realpath "$2")"; shift 2
cd "$cd_root"
GEN="${TLAC_GEN:-Generated}"            # Lean output
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT

echo "== 1. translate"
lake build -q tlac Tlac
.lake/build/bin/tlac "$tla" "$cfg" "$tmp" "$@"
lean="$(ls "$tmp"/*.lean)"; name="$(basename "$lean" .lean)"
work="build/$name"; mkdir -p "$work" "$GEN" "$GEN/c"
cp "$lean" "$GEN/$name.lean"; cp "$tmp/$name.inits" "$work/inits"

echo "== 2. check proofs (Lean kernel)"
lake build "Generated.$name"

echo "== 3. emit C"
printf 'import Generated.%s\ndef main := Tlac.toolMain %s.prog\n' "$name" "$name" > "$work/Tool.lean"
tool() { lake env lean --run "$work/Tool.lean" "$@"; }
tool c "$work"
cp "$work/$name.c" "$work/$name.h" "$GEN/c/"
CFLAGS="-std=c11 -Wall -Wextra -Werror -Ic -I$work"
for cc in gcc clang; do
  command -v $cc >/dev/null || { echo "  $cc not found, skipped"; continue; }
  $cc $CFLAGS -O2 -DTLAC_META="\"${name}_meta.h\"" c/driver.c "$work/$name.c" -o "$work/driver-$cc" &
  $cc $CFLAGS -O1 -g -fsanitize=undefined,address -fno-sanitize-recover=all \
    -DTLAC_META="\"${name}_meta.h\"" c/driver.c "$work/$name.c" -o "$work/driver-$cc-san" &
done
wait

echo "== 4. test C against the Lean semantics"
tool vectors "$work/inits" "${TLAC_STATES:-3000}" > "$work/states.txt"
tool expect < "$work/states.txt" > "$work/expected.txt"
ls "$work"/driver-* >/dev/null
for d in "$work"/driver-gcc "$work"/driver-clang "$work"/driver-gcc-san "$work"/driver-clang-san; do
  [ -x "$d" ] || continue
  "$d" vec < "$work/states.txt" > "$work/actual.txt"
  cmp "$work/expected.txt" "$work/actual.txt" || { diff "$work/expected.txt" "$work/actual.txt" | head -5; echo "VECTOR MISMATCH: $d" >&2; exit 1; }
  echo "  $(basename "$d"): $(wc -l < "$work/expected.txt") result lines identical"
done
for seed in 1 2 3; do
  "$(ls "$work"/driver-*-san | head -1)" trace $seed "${TLAC_STEPS:-5000}" > "$work/trace$seed.txt"
  echo "  trace seed $seed: $(tool replay < "$work/trace$seed.txt")"
done
echo "== done: $GEN/$name.lean, $GEN/c/$name.{h,c}"
