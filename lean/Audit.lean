import Virial
import Lean.Util.CollectAxioms

open Lean

/- Fail on an unapproved transitive axiom, including a placeholder or native reduction. -/
run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut total := 0
  for (name, info) in env.constants.toList do
    unless (`Virial).isPrefixOf name do continue
    match info with
    | .thmInfo _ | .axiomInfo _ =>
      let deps ← collectAxioms name
      for dep in deps do
        unless allowed.contains dep do
          throwError m!"{name} depends on {dep}"
      total := total + 1
    | _ => pure ()
  if total == 0 then throwError "No Virial theorems were imported"
  logInfo m!"Axiom check passed for {total} Virial declarations"
