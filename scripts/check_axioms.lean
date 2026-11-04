import DimTor
import Lean.Util.CollectAxioms

/-! Check every declaration in this project, including transitive proof dependencies. -/

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut checked := 0
  for (name, _) in env.constants.toList do
    if (`DimTor).isPrefixOf name then
      let axioms ← Lean.collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError "{name} depends on the forbidden axiom {axiomName}"
      checked := checked + 1
  if checked == 0 then
    throwError "No DimTor declarations were checked"
  logInfo m!"Checked {checked} DimTor declarations: only the three standard axioms occur."
