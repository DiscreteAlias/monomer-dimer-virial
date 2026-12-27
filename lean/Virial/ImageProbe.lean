import Virial.ImageRecords

/-! Negative controls for strictness and list shape. -/
namespace Virial.Grid

theorem missing_output : fourTest.replay [0] [] = false := by decide +kernel
theorem extra_output : fiveTest.replay [] [0] = false := by decide +kernel

/-- Even a disk around zero must be rejected at equality with the rounded cutoff. -/
theorem reject_cutoff :
    liftTest.passes 0 ⟨⟨0,0⟩,liftTest.cutoff-1⟩ = false := by decide +kernel

/-- At exact tangency the boundary must fail, while access needs only the modulus test. -/
def tangent : Box :=
  ⟨⟨fourTest.target.x + fourTest.gap, fourTest.target.y⟩,0⟩

theorem reject_tangent : fourTest.passes 0 tangent = false := by decide +kernel
theorem allow_access : fourTest.passes (4*10^10) tangent = true := by decide +kernel

end Virial.Grid
