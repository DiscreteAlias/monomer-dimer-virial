import Virial
import Lean.Util.CollectAxioms

open Lean

-- Require these particular public statements as well as a nonempty library.
#check Virial.BlockGeometry.k33_dimension
#check Virial.BlockGeometry.k44_dimension
#check Virial.BlockGeometry.k33_example
#check Virial.BlockGeometry.k44_example
#check Virial.BlockGeometry.optimal_interblock_rigidity
#check Virial.Crystal.four
#check Virial.Crystal.six
#check Virial.Hex.six
#check Virial.Crystal.Shear.four
#check Virial.Crystal.Shear.six
#check Virial.Hex.Tilt.six
#check Virial.Crystal.primitive_four
#check Virial.Crystal.primitive_six
#check Virial.Hex.primitive_six
#check Virial.Cell.translated
#check Virial.Cell.unique
#check Virial.Cell.rank
#check Virial.Realization.automorphism
#check Virial.ReturnTail.return_tail
#check Virial.Signs.pringsheim
#check Virial.Signs.sign_conclusion
#check Virial.Pressure.four_signs_of_contour
#check Virial.Pressure.four_signs_of_circle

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
