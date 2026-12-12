import ChenXiao
import Lean

/-!
Run with lake env lean Audit.lean. This file is outside the library so
that importing the development does not repeatedly execute the audit.
Axioms and propositions supplied as hypotheses are different things.
This scan concerns the former only. See STATUS.md for the latter.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut names : Array Name := #[]
  let mut n : Nat := 0
  for (name, ci) in env.constants.toList do
    unless (`ChenXiao).isPrefixOf name do continue
    if let .axiomInfo _ := ci then throwError "Project axiom {name}"
    if ci.isUnsafe then throwError "Unsafe declaration {name}"
    if let .thmInfo _ := ci then
      names := names.push name
    if let .defnInfo _ := ci then
      n := n+1
      for a in ← collectAxioms name do
        unless allowed.contains a do throwError "Unexpected axiom {a} in {name}"
  let mut used : List Name := []
  for name in names.qsort (fun a b => a.toString < b.toString) do
    let axs ← collectAxioms name
    for a in axs do
      unless allowed.contains a do throwError "Unexpected axiom {a} in {name}"
      unless used.contains a do used := a :: used
    logInfo m!"PASS {name}  {axs.toList}"
  logInfo m!"Checked {names.size} theorem constants and {n} definitions, including generated declarations. Axioms used {used}."
