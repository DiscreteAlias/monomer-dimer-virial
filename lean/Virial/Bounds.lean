import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Real scalar bounds used by the outward-rounded density checker. -/
namespace Virial.Bounds

/-- Absorb the proposal error into the disk radius. This is the last inequality
in the Green function enclosure in section 2 of the additional calculation. -/
theorem flux_bound {h d e v : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hv : 0 ≤ v) (hh : 0 < h - d - 2*e) :
    (d+e) * (1 + (d+e)/(h-d)) * (v/(h-e)) ≤ (d+e)*v/(h-d-2*e) := by
  have h₁ : 0 < h-d := by linarith
  have h₂ : 0 < h-e := by linarith
  have hm : 1 + (d+e)/(h-d) = (h+e)/(h-d) := by
    rw [← div_self h₁.ne', ← add_div]
    congr 1
    ring
  rw [hm, ← mul_div_assoc (d+e) (h+e) (h-d), div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos h₁ h₂) hh).mpr
  have aux : (h+e) * (h-d-2*e) ≤ (h-d)*(h-e) := by
    nlinarith [mul_nonneg he (add_nonneg hd he)]
  linarith only [mul_le_mul_of_nonneg_left aux (mul_nonneg (add_nonneg hd he) hv)]

/-- A bounding rectangle suffices for the spectral numerator throughout a contour. -/
theorem sector {x y a b t : ℝ} (ha : 0 ≤ a) (hx : a ≤ x)
    (hy : 0 ≤ y) (hb : y ≤ b) (h : t < 3*a^2-b^2) :
    t < 3*x^2-y^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (add_nonneg (ha.trans hx) ha),
    mul_nonneg (sub_nonneg.mpr hb) (add_nonneg (hy.trans hb) hy)]

/-- Four-dimensional rectangle and enclosing boxes of the two six-dimensional
circles. All coordinates are exact rationals, with the radius included. -/
theorem sector_cutoffs :
    (12 : ℝ) < 3*(2218/1000)^2-(210/1000)^2 ∧
    (12 : ℝ) < 3*((2304846-60000)/1000000)^2-((159094+60000)/1000000)^2 ∧
    (16 : ℝ) < 3*((2881293-60000)/1000000)^2-((211385+60000)/1000000)^2 := by
  norm_num

/-- The spectral estimate beyond height eight is strictly below every cutoff. -/
theorem access_cutoffs :
    (12 : ℝ) < 8^2*(9932/10000)^2 ∧
    (12 : ℝ) < 8^2*(97/100)^2 ∧
    (16 : ℝ) < 8^2*(94/100)^2 := by
  norm_num

end Virial.Bounds
