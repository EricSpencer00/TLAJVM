#!/usr/bin/env bash
# Everything that must succeed and, just as important, everything that must fail.
#   TLC_CP   classpath with tla2tools.jar; without it the TLC comparisons are SKIPPED (and say so)
set -uo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
T="$(mktemp -d)"; trap 'rm -rf "$T"' EXIT
fails=0; ok() { echo "ok    $*"; }; bad() { echo "FAIL  $*"; fails=$((fails + 1)); }
lake build -q Tlac tlac || exit 1
tlac=.lake/build/bin/tlac
flags() { cat "examples/$1/flags" 2>/dev/null; }
specs="microwave:Microwave oven:Oven mutex:Mutex clock:Clock"
lean() { lake env lean "$@"; }

echo "# runtime helpers"
gcc -std=c11 -Wall -Wextra -Werror -fsanitize=undefined -Ic tests/rt_test.c -o "$T/rt" && "$T/rt" >/dev/null && ok "tlac_rt.h against 128-bit arithmetic" || bad runtime

echo "# full pipeline"
for s in $specs; do
  d=${s%:*}; n=${s#*:}
  cat "Generated/$n.lean" "Generated/c/$n.h" "Generated/c/$n.c" > "$T/$n.committed" 2>/dev/null || rm -f "$T/$n.committed"
  if ./run.sh examples/$d/$n.tla examples/$d/$n.cfg $(flags $d) > "$T/$n.log" 2>&1; then
    ok "$n: $(grep -c 'identical' "$T/$n.log") builds match on $(grep -c '^S' build/$n/expected.txt) states; 4 traces replayed"; grep 'note: no trace' "$T/$n.log"
    grep -o "audit $n:.*" "$T/$n.log" | sed 's/^/      /'
  else bad "$n pipeline"; tail -20 "$T/$n.log"; fi
  [ -e "$T/$n.committed" ] || { echo "      $n: no committed module to compare"; continue; }
  cat "Generated/$n.lean" "Generated/c/$n.h" "Generated/c/$n.c" | cmp -s "$T/$n.committed" - && ok "$n: committed Lean and C are up to date" || bad "$n: committed Lean or C is stale"
done
lake env leanchecker Tlac.Correct Tlac.Bounds Tlac.Machine $(for s in $specs; do echo Generated.${s#*:}; done) > "$T/out" 2>&1 && ok "leanchecker replays all proofs in a fresh kernel" || bad "leanchecker: $(head -3 "$T/out")"
lake build -q Theorems.MicrowaveLiveness && ok "Microwave: HeatLiveness refuted in Lean" || bad "MicrowaveLiveness"

echo "# front end rejects what it does not support"
for f in tests/reject/*.tla; do
  n=$(basename "$f" .tla); cfg=tests/reject/$n.cfg; [ -e "$cfg" ] || cfg=tests/reject/default.cfg
  out="$($tlac "$f" "$cfg" "$T/rej" 2>&1)"; rc=$?
  [ $rc -ne 0 ] && grep -qF "$(cat tests/reject/$n.expect)" <<< "$out" && ok "$n" || bad "$n: rc=$rc $out"
done

echo "# Lean rejects false or unsupported claims"
must_reject() { # description, module, pattern expected in the errors
  if lean "$2" > "$T/out" 2>&1; then bad "$1: accepted"
  elif grep -q "$3" "$T/out"; then ok "$1"; else bad "$1: failed for another reason"; head -5 "$T/out"; fi
}
# The door interlock is removed: Safe is false. tlac finds the trace; with the search cut short, the proof fails.
mkdir -p "$T/m"; python3 - "$T/m/Microwave.tla" <<'PY'
import sys
s = open("examples/microwave/Microwave.tla").read()
old = "/\\ door' = OPEN\n/\\ radiation' = OFF\n/\\ UNCHANGED <<time, power>>"
assert s.count(old) == 1
open(sys.argv[1], "w").write(s.replace(old, "/\\ door' = OPEN\n/\\ UNCHANGED <<time, power, radiation>>"))
PY
out="$($tlac "$T/m/Microwave.tla" examples/microwave/Microwave.cfg "$T/m" 2>&1)" && bad "unsafe microwave accepted" || { grep -q "invariant Safe is violated" <<< "$out" && ok "unsafe microwave: counterexample found" || bad "unsafe microwave: $out"; }
$tlac "$T/m/Microwave.tla" examples/microwave/Microwave.cfg "$T/m" --limit 1 2>/dev/null
must_reject "unsafe microwave: proof fails when the search is skipped" "$T/m/Microwave.lean" "grind"
$tlac examples/mutex/Mutex.tla examples/mutex/Mutex.cfg "$T/m" 2>/dev/null
must_reject "true but non-inductive invariant is not claimed without --strengthen" "$T/m/Mutex.lean" "grind"
# run.sh with an unprovable module: must fail, and must not leave C behind.
cp Generated/Mutex.lean "$T/keep.lean"; cp -r Generated/c "$T/keepc"
./run.sh examples/mutex/Mutex.tla examples/mutex/Mutex.cfg > "$T/out" 2>&1 && bad "run.sh accepted an unproved spec" || { [ ! -e Generated/c/Mutex.c ] && ok "run.sh fails without leaving C when a proof fails" || bad "run.sh left C behind"; }
cp "$T/keep.lean" Generated/Mutex.lean; cp "$T"/keepc/Mutex.* Generated/c/
lake build -q Generated.Mutex >/dev/null || bad "restoring Mutex"
# Tampering with the compiled program breaks its link to the specification.
sed 's/⟨.str, 2, (.str "OFF")⟩,/⟨.str, 2, (.var .str 2)⟩,/' Generated/Microwave.lean > "$T/m/Tampered.lean"
must_reject "tampered program" "$T/m/Tampered.lean" "error"
sed 's/^  tlac_inductive .*/  sorry/' Generated/Microwave.lean > "$T/m/Sorry.lean"
must_reject "sorry is caught by the audit" "$T/m/Sorry.lean" "audit: .*sorryAx"
sed 's/^end Microwave$/axiom cheat : False\nend Microwave/' Generated/Microwave.lean > "$T/m/Axiom.lean"
must_reject "custom axiom is caught by the audit" "$T/m/Axiom.lean" "is an axiom"

echo "# the vectors detect wrong C"
mutant() { # description, spec name, sed script, file
  local n=$2 w="$T/c$RANDOM"; mkdir -p "$w"; cp build/$n/$n.[ch] "build/$n/${n}_meta.h" c/tlac_rt.h c/driver.c "$w"
  sed -i "$3" "$w/$4"; cmp -s "$w/$4" "$( [ -e build/$n/$4 ] && echo build/$n/$4 || echo c/$4)" && { bad "$1: mutation did not apply"; return; }
  gcc -std=c11 -w -I"$w" -DTLAC_META="\"${n}_meta.h\"" "$w/driver.c" "$w/$n.c" -o "$w/d" || { bad "$1: does not compile"; return; }
  "$w/d" vec < build/$n/states.txt | cmp -s - build/$n/expected.txt && bad "$1: NOT detected" || ok "$1"
}
mutant "wrong constant"                Microwave 's/INT64_C(3), &ovf/INT64_C(2), \&ovf/' Microwave.c
mutant "strict comparison weakened"    Oven      's/ < /<=/g' Oven.c
mutant "overflow check dropped"        Microwave 's/if (ovf) return TLAC_OVERFLOW;//' Microwave.c
mutant "division truncates"            Clock     's/return a % k < 0 ? q - 1 : q;/return q;/' tlac_rt.h
mutant "modulus keeps the sign"        Clock     's/return r < 0 ? r + k : r;/return r;/' tlac_rt.h
mutant "&& became ||"                  Mutex     's/ && / || /' Mutex.c
mutant "actions swapped in the switch" Oven      's/return Oven_do_OpenDoor/return Oven_do_CloseDoor/' Oven.c
# Replay must notice a trace that Lean disagrees with.
sed '50s/ [0-9-]*$/ 7/' build/Oven/trace1.txt | lake env lean --run build/Oven/Tool.lean replay > "$T/out" 2>&1 && bad "forged trace accepted" || { grep -q MISMATCH "$T/out" && ok "forged trace" || bad "forged trace: $(cat "$T/out")"; }

echo "# TLA+ to Lean, against TLC (tested, not proved)"
if [ -n "${TLC_CP:-}" ]; then
  for s in $specs; do
    d=${s%:*}; n=${s#*:}
    lake env lean --run build/$n/Tool.lean graph build/$n/inits 100000 > "$T/$n.graph" || { bad "$n: no graph"; continue; }
    m="$(python3 tests/tlc_compare.py examples/$d/$n.tla examples/$d/$n.cfg "$T/$n.graph" 2>&1)" && ok "$m" || bad "$m"
  done
  pids=(); for seed in 1 2 3 4; do python3 tests/fuzz_frontend.py $tlac "${FUZZ:-1200}" $seed > "$T/fuzz$seed" 2>&1 & pids+=($!); done
  for i in 0 1 2 3; do wait ${pids[$i]} && ok "$(cat "$T/fuzz$((i + 1))")" || bad "$(cat "$T/fuzz$((i + 1))")"; done
else echo "SKIPPED: TLC_CP is not set"; fi

echo; [ $fails -eq 0 ] && echo "all tests passed" || { echo "$fails failure(s)"; exit 1; }
