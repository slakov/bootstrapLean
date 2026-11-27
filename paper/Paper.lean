import Paper.Density
import Paper.Generations
import Paper.Local
import Paper.Lower
import Paper.Manuscript
import Paper.RealValues
import Paper.Scales
import Paper.Towers
import Paper.Upper
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Audit the additional paper-facing theorems and every dependency they use,
including theorems imported from mathlib and the finite probability proofs. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut state : CollectAxioms.State := {}
  let mut count := 0
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless `Paper |>.isPrefixOf env.header.moduleNames[idx]! do continue
    match info with
    | .axiomInfo _ => throwError "Paper axiom {name}"
    | .thmInfo _ =>
      let (_, next) := ((CollectAxioms.collect name).run env).run state
      for dep in next.axioms do
        unless allowed.contains dep do throwError "Unexpected axiom {dep} in {name}"
      state := next
      count := count + 1
    | _ => pure ()
  if count == 0 then throwError "No paper theorems found"
  logInfo m!"Audited axiom dependencies of {count} paper-facing theorems"
