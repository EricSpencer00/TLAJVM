import Lean
/-!
# Axiom audit

Adapted from `specs/lean/Titanium/Audit.lean` of TitaniumLEAN (https://github.com/miolini/tlean,
commit 371a7ef8), Copyright 2026 TitaniumLEAN Contributors, Apache License 2.0 (see
`THIRD_PARTY.md`). Changed: takes the namespace as a parameter, drops the per-namespace accounting,
fails on an empty namespace, and reports the number of theorems.
-/
namespace Tlac
open Lean

def allowedAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice]

/-- Fail unless every declaration below `ns` is free of `sorry`, `native_decide`, custom axioms and
`unsafe` code (compiler-generated `_unsafe_rec`-style helpers excepted). -/
def audit (ns : Name) : CoreM Unit := do
  let env ← getEnv
  let mut thms := 0
  let mut decls := 0
  for (nm, info) in env.constants.toList do
    if ns.isPrefixOf nm then
      if info matches .axiomInfo _ then throwError "audit: {nm} is an axiom"
      if info.isUnsafe && !nm.isInternal then throwError "audit: {nm} is unsafe"
      if nm.isInternal then continue
      for ax in ← collectAxioms nm do
        unless allowedAxioms.contains ax do throwError "audit: {nm} depends on {ax}"
      decls := decls + 1
      if info matches .thmInfo _ then thms := thms + 1
  if thms == 0 then throwError "audit: no theorems below {ns}"
  IO.println s!"audit {ns}: {decls} declarations, {thms} theorems, axioms within \{propext, Quot.sound, Classical.choice}"

end Tlac
