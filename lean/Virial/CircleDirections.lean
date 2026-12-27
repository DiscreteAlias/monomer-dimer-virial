import Virial.DirectionGrid
import Mathlib.Tactic.IntervalCases

/-! Cover the entire unit circle by the four rational quarter arcs.
The inverse on the first quadrant is t = Im u / (1 + Re u). -/
noncomputable section
namespace Virial.Grid
open Complex

def quarter : ℕ → ℂ
  | 0 => 1
  | 1 => I
  | 2 => -1
  | _ => -I

theorem first_arc {u : ℂ} (hu : ‖u‖ = 1) (hx : 0 ≤ u.re) (hy : 0 ≤ u.im) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, arc t = u := by
  have hp : 0 < 1 + u.re := by linarith
  have hm : u.im ≤ 1 := (le_abs_self _).trans ((abs_im_le_norm u).trans_eq hu)
  have hs : u.re*u.re + u.im*u.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hu, one_pow]
  refine ⟨u.im/(1+u.re), ⟨div_nonneg hy hp.le, (div_le_one hp).mpr (by linarith)⟩, ?_⟩
  rw [arc, div_eq_iff (bottom_ne _)]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, -Complex.ofReal_div] <;>
    field_simp <;> nlinarith

theorem all_arcs {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ j < 4, ∃ t ∈ Set.Icc (0:ℝ) 1, quarter j * arc t = u := by
  rcases le_total 0 u.re with hx|hx <;> rcases le_total 0 u.im with hy|hy
  · obtain ⟨t,ht,he⟩ := first_arc hu hx hy
    exact ⟨0,by decide,t,ht,by rw [quarter, one_mul, he]⟩
  · obtain ⟨t,ht,he⟩ := first_arc (u:=I*u) (by simp [hu])
      (by simpa using hy) (by simpa using hx)
    exact ⟨3,by decide,t,ht,by rw [show quarter 3 = -I from rfl, he, neg_mul, ← mul_assoc, I_mul_I]; simp⟩
  · obtain ⟨t,ht,he⟩ := first_arc (u:=-(I*u)) (by simp [hu])
      (by simpa using hy) (by simpa using hx)
    exact ⟨1,by decide,t,ht,by rw [quarter, he, mul_neg, ← mul_assoc, I_mul_I]; simp⟩
  obtain ⟨t,ht,he⟩ := first_arc (u:= -u) (by simpa using hu)
    (by simpa using hx) (by simpa using hy)
  exact ⟨2,by decide,t,ht,by rw [quarter, he]; simp⟩

theorem round_point (d : Comparison) {j : ℕ} (hj : j < 4) (t : ℝ) :
    (roundCurve d.x d.y j).atTime t =
      d.origin.center + (val circleRadius : ℂ) * (quarter j * arc t) := by
  have he : (roundCurve d.x d.y j).step.center = (val circleRadius : ℂ) * quarter j := by
    interval_cases j <;> apply Complex.ext <;>
      norm_num [roundCurve, micro, Point.center, quarter, val, circleRadius, Q]
  have hc : (roundCurve d.x d.y j).circular = true := by interval_cases j <;> rfl
  have hs : (roundCurve d.x d.y j).start = d.origin := by interval_cases j <;> rfl
  rw [Curve.atTime, hs, he, hc, if_pos rfl, mul_assoc]

end Virial.Grid
