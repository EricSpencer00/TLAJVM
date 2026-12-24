# tlac: TLA+ to checked Lean 4 and C

    ./run.sh SPEC.tla SPEC.cfg [--invariant A,B] [--strengthen A,B]

`tlac` turns a finite-variable TLA+ specification into

* `Generated/<Spec>.lean`: a readable Lean model, proofs of type safety and of every requested
  invariant, and the program that is compiled to C together with a proof that it has the same
  transitions as the model;
* `Generated/c/<Spec>.{h,c}`: portable C (GCC or Clang), written only after Lean accepts the module.

It then runs the C against the Lean semantics.

## What is proved and what is only tested

| Step | Status |
|---|---|
| TLA+ text to the Lean model (parser, elaborator) | **Tested, not proved.** Compared with SANY/TLC: full state graphs of the examples, and random expressions |
| Type safety and invariants of the model, for all reachable states and all behaviours | **Proved**, per spec (`type_safety`, `X_invariant`, `X_always`) |
| Model and compiled program have the same transitions | **Proved**, per spec (`next_link`, `init_link`) |
| Compiled program to MiniC, including `int64_t` overflow, string encoding and short-circuiting | **Proved**, once for all specs (`exec_act`, `run_pred` in `Tlac/Correct.lean`) |
| After `init` and any sequence of action calls, the C state represents a reachable, hence safe, state | **Proved**, about MiniC (`c_safety`) |
| No overflow on reachable states | **Proved** when bounds are found (`c_no_overflow`); otherwise the module says so |
| MiniC to C text (`Tlac/Print.lean`), the `_step` dispatcher, `c/tlac_rt.h` | **Tested, not proved.** Every action on every explored state plus `int64_t` edge states, and random traces |
| MiniC semantics agree with ISO C; GCC/Clang are correct | **Assumed**, exercised by the same tests with two compilers and UBSan/ASan |
| Temporal properties (`PROPERTY`, fairness) | **Not proved**; reported in a note |

So the C *text* is not itself verified: the proofs stop at MiniC, a formal semantics of the C forms
that the printer emits. The compiler's front end is not trusted for the invariants of the *Lean* model,
but a misreading of your TLA+ would yield a proof about the wrong model. Part 1 of each generated module
is short and mirrors the source line by line so that you can compare them.

The theorems use only `propext`, `Quot.sound` and `Classical.choice`; each generated module ends with an
audit that rejects `sorry`, `native_decide`, extra axioms and `unsafe`.

Conditions on callers of the C code: start from `<Spec>_init`, change the state only through the
actions, and do not call them concurrently on one state.

## Supported TLA+

Integer, Boolean and string variables; `CONSTANT`s from the cfg (integers, Booleans, strings, model
values, finite sets of these); `ASSUME` (evaluated); operators with parameters; `LET`, `IF`; bounded
`\E` and `\A` over constant sets; `\in` with ranges, enumerations, `\cup \cap \`, `Nat`, `Int`,
`BOOLEAN`; `+ - *`, and `\div`, `%` by a positive constant; `x' \in S`; `UNCHANGED`.

Functions, records, sequences, sets as values, `CHOOSE`, `CASE`, `INSTANCE` and recursion are rejected with an
error, never approximated. Values are those of the cfg: the theorems are about that instance, not
about all constants.

If an invariant is true but not inductive, the proof fails. Name an operator from the spec that
completes it with `--strengthen` (it is proved too); see `examples/mutex`.

## Examples

| Spec | Notes |
|---|---|
| `examples/microwave` | From [tla-microwave](https://github.com/EricSpencer00/tla-microwave). `Safe` is proved for unbounded `time`; the cfg's `CONSTRAINT` is not needed. Its `HeatLiveness` property is **false**: see `Theorems/MicrowaveLiveness.lean` |
| `examples/oven` | From [tla-walk-in-oven](https://github.com/EricSpencer00/tla-walk-in-oven). Its cfg lists no invariants, so TLC checks none; `flags` requests `Inv1` to `Inv4`, and all are proved |
| `examples/mutex` | Model values, parameters, quantifiers, strengthening |
| `examples/clock` | Negative division and modulus, products, nondeterministic assignment |

## Tests

    tests/run_tests.sh                       # TLC comparisons are skipped, visibly, without TLC_CP
    TLC_CP=/path/to/tla2tools.jar tests/run_tests.sh

These include checks that must fail: unsafe and non-inductive specs, tampered programs, `sorry`, mutated C and a forged trace.

Requires Lean (version in `lean-toolchain`), GCC, Python 3; Clang and Java are optional.

## Layout

`Tlac/Core.lean` semantics of the TLA+ core · `Tlac/MiniC.lean` semantics of the C fragment ·
`Tlac/Compile.lean` lowering · `Tlac/Correct.lean` its proof · `Tlac/Bounds.lean` verified overflow check ·
`Tlac/Print.lean` C printer (trusted) · `Tlac/Front/` parser, elaborator, invariant inference, emitter ·
`Tlac/Tool.lean` test oracle.

See `THIRD_PARTY.md` for what was reused from TitaniumLEAN.
