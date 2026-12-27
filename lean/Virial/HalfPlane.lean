import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite comparison for forward messages. Inversion preserves the
normalized squared difference. A strict bound for the input stays strict
when any number of child pairs satisfy the corresponding weak bound. -/
noncomputable section
namespace Virial.Forward

def gap (x y : ℂ) : ℝ := ‖x-y‖^2 / (x.im*y.im)

theorem upper_ne {x : ℂ} (h : 0 < x.im) : x ≠ 0 := by
  rintro rfl
  simp at h

theorem inv_lower {x : ℂ} (h : 0 < x.im) : (x⁻¹).im < 0 := by
  rw [Complex.inv_im, Complex.normSq_eq_norm_sq]
  have := norm_pos_iff.mpr (upper_ne h)
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

theorem gap_inv {x y : ℂ} (hx : 0 < x.im) (hy : 0 < y.im) :
    gap x⁻¹ y⁻¹ = gap x y := by
  have ex := upper_ne hx
  have ey := upper_ne hy
  have nx := norm_pos_iff.mpr ex
  have ny := norm_pos_iff.mpr ey
  have he : x⁻¹-y⁻¹ = (y-x)/(x*y) := by field_simp
  rw [gap, he, norm_div, norm_mul, norm_sub_rev, Complex.inv_im, Complex.inv_im,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, gap]
  field_simp

private theorem cross_term {x y u v r s t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v) (ht : 0 ≤ t)
    (hr : r^2 ≤ t * (x*y)) (hs : s^2 ≤ t * (u*v)) :
    2*r*s ≤ t * (x*v+y*u) := by
  have hp := mul_le_mul hr hs (sq_nonneg _) (by positivity)
  have hsq : (2*r*s)^2 ≤ (t*(x*v+y*u))^2 := by
    nlinarith only [hp, sq_nonneg (t*(x*v-y*u))]
  exact le_of_sq_le_sq hsq (by positivity)

theorem gap_step {x y u v : ℂ} {t : ℝ}
    (hx : 0 < x.im) (hy : 0 < y.im) (hu : u.im < 0) (hv : v.im < 0)
    (h : gap x y < t) (k : gap u v ≤ t) : gap (x-u) (y-v) < t := by
  have ht : 0 ≤ t := (div_nonneg (sq_nonneg _) (mul_pos hx hy).le).trans h.le
  have hr := (div_lt_iff₀ (mul_pos hx hy)).mp h
  have hs := (div_le_iff₀ (mul_pos_of_neg_of_neg hu hv)).mp k
  have hh := cross_term hx hy (neg_pos.mpr hu) (neg_pos.mpr hv) ht hr.le
    (s := ‖u-v‖) (by rwa [neg_mul_neg])
  rw [gap, Complex.sub_im, Complex.sub_im, div_lt_iff₀ (mul_pos (sub_pos.mpr (hu.trans hx)) (sub_pos.mpr (hv.trans hy)))]
  have he : (x-u)-(y-v) = (x-y)-(u-v) := by ring
  rw [he]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2)
    (by nlinarith only [hr, hs, hh])

variable {ι : Type*}
def denom (z : ℂ) (x : ι → ℂ) (l : List ι) := z - (l.map x).sum

theorem denom_im {x : ι → ℂ} (h : ∀ i, (x i).im ≤ 0) (z : ℂ) (l : List ι) :
    z.im ≤ (denom z x l).im := by
  unfold denom
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, add_comm (x i), sub_add_eq_sub_sub, Complex.sub_im]
    exact ih.trans (le_sub_self_iff.mpr (h i))

theorem denom_gap {x y : ι → ℂ} {z w : ℂ} {t : ℝ}
    (hz : 0 < z.im) (hw : 0 < w.im) (hx : ∀ i, (x i).im < 0) (hy : ∀ i, (y i).im < 0)
    (h : gap z w < t) (k : ∀ i, gap (x i) (y i) ≤ t) (l : List ι) :
    gap (denom z x l) (denom w y l) < t := by
  induction l with
  | nil => simpa [denom] using h
  | cons i l ih =>
    have hi := gap_step (hz.trans_le (denom_im (fun j => (hx j).le) z l))
      (hw.trans_le (denom_im (fun j => (hy j).le) w l)) (hx i) (hy i) ih (k i)
    simpa only [denom, List.map_cons, List.sum_cons, add_comm (x i), add_comm (y i), sub_add_eq_sub_sub] using hi

end Virial.Forward
