#!/usr/bin/env bash
# TLA+ in; checked Lean module and C out.
#   run.sh SPEC.tla SPEC.cfg [tlac flags]
# C is generated from a module that Lean has accepted, and published only after the tests pass.
set -euo pipefail
cd_root="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
[ $# -ge 2 ] || { echo "usage: run.sh SPEC.tla SPEC.cfg [--invariant A,B] [--strengthen A,B] [--limit N]" >&2; exit 64; }
tla="$(realpath "$1")"; cfg="$(realpath "$2")"; shift 2
cd "$cd_root"
GEN=Generated
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT

echo "== 1. translate"
lake build -q tlac Tlac
.lake/build/bin/tlac "$tla" "$cfg" "$tmp" "$@"
lean="$(ls "$tmp"/*.lean)"; name="$(basename "$lean" .lean)"
work="build/$name"; mkdir -p "$work" "$GEN" "$GEN/c"
rm -f "$GEN/c/$name.c" "$GEN/c/$name.h"   # never leave C from an earlier, accepted version
cp "$lean" "$GEN/$name.lean"; cp "$tmp/$name.inits" "$work/inits"

echo "== 2. check proofs (Lean kernel)"
lake build "Generated.$name"

echo "== 3. emit C"
printf 'import Generated.%s\ndef main := Tlac.toolMain %s.prog\n' "$name" "$name" > "$work/Tool.lean"
tool() { lake env lean --run "$work/Tool.lean" "$@"; }
tool c "$work"
CFLAGS="-std=c11 -Wall -Wextra -Werror -Ic -I$work"
META="-DTLAC_META=\"${name}_meta.h\""
drivers=()
for cc in gcc clang; do
  command -v $cc >/dev/null || { echo "  $cc not found, skipped"; continue; }
  $cc $CFLAGS -O2 "$META" c/driver.c "$work/$name.c" -o "$work/driver-$cc"
  drivers+=("$work/driver-$cc")
done
gcc $CFLAGS -O1 -g -fsanitize=undefined,address -fno-sanitize-recover=all "$META" c/driver.c "$work/$name.c" -o "$work/driver-san"
drivers+=("$work/driver-san")

echo "== 4. test C against the Lean semantics"
tool vectors "$work/inits" "${TLAC_STATES:-3000}" > "$work/states.txt"
tool expect < "$work/states.txt" > "$work/expected.txt"
for d in "${drivers[@]}"; do
  "$d" vec < "$work/states.txt" > "$work/actual.txt"
  cmp "$work/expected.txt" "$work/actual.txt" || { diff "$work/expected.txt" "$work/actual.txt" | head -5; echo "VECTOR MISMATCH: $d" >&2; exit 1; }
  echo "  $(basename "$d"): $(wc -l < "$work/expected.txt") result lines identical"
done
# C chooses the steps, Lean checks them: from Spec_init(), then from the middle and last initial state.
total=$(wc -l < "$work/inits")
trace() { # seed, state...
  local seed=$1; shift
  "$work/driver-san" trace $seed "${TLAC_STEPS:-5000}" "$@" > "$work/trace$seed.txt"
  tool replay < "$work/trace$seed.txt" > "$work/replay$seed.txt"
}
pids=()
trace 1 & pids+=($!)
trace 2 $(sed -n "$((total / 2 + 1))p" "$work/inits") & pids+=($!)
trace 3 $(tail -1 "$work/inits") & pids+=($!)
trace 4 & pids+=($!)
for p in "${pids[@]}"; do wait $p; done
for seed in 1 2 3 4; do sed "s/^/  trace $seed: /" "$work/replay$seed.txt"; done
# An action is untested by traces only if every trace missed it (the vectors above still cover it).
never="$(cat "$work"/replay[1-4].txt | grep -o '[A-Za-z0-9_]*=[1-9][0-9]*' | cut -d= -f1 | sort -u > "$work/taken"
  "$work/driver-san" vec < <(head -1 "$work/states.txt") | tail -n +3 | cut -d' ' -f1 | sort -u | comm -23 - "$work/taken" | tr '\n' ' ')"
[ -z "$never" ] || echo "  note: no trace took: $never"
cp "$work/$name.c" "$work/$name.h" "$GEN/c/"
echo "== done: $GEN/$name.lean, $GEN/c/$name.{h,c}"
