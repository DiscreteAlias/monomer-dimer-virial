import Virial.RectangleTable
import Virial.ImageTests

/-! Sufficient integer tests for both logarithm branches. The tests
enclose the whole image disk translated by the winding target. -/
noncomputable section
namespace Virial.Rect
open Grid Complex

structure Hit (v : Point) (r : ℕ) (w : ℂ) : Prop where
  close : ‖w-v.center‖ ≤ val r
  clear : val r < ‖v.center‖

variable {v : Point} {r : ℕ} {w : ℂ}

theorem shifted {p : Point} {b : Box} (hx : b.has w)
    (hd : (b.r:ℤ)^2 < (b.p.delta p).sq) :
    Hit (b.p.delta p) b.r (w-p.center) := by
  have he : (b.p.delta p).center = b.p.center - p.center := Point.center_delta_raw _ _
  constructor
  · rw [he,sub_sub_sub_cancel_right]
    exact hx
  rw [he]
  exact Point.separate hd

theorem Hit.above (h : Hit v r w) (hy : (r:ℤ) < v.y) : 0 < w.im := by
  have hr : val r < v.center.im :=
    div_lt_div_of_pos_right (by exact_mod_cast hy) scale_pos
  have hi := (abs_le.mp ((abs_im_le_norm _).trans h.close)).1
  rw [sub_im] at hi
  linarith

theorem Hit.below (h : Hit v r w) (hy : v.y < -(r:ℤ)) : w.im < 0 := by
  have hr : v.center.im < -val r := by
    rw [val, ← neg_div]
    exact div_lt_div_of_pos_right (by exact_mod_cast hy) scale_pos
  have hi := (abs_le.mp ((abs_im_le_norm _).trans h.close)).2
  rw [sub_im] at hi
  linarith

private theorem slit {c : ℂ} (hc : 0 < c.re) (hd : ‖w-c‖ < ‖c‖) : w ∈ slitPlane := by
  change 0 < w.re ∨ w.im ≠ 0
  by_cases hi : w.im = 0
  · left
    by_contra! hr
    have hs := mul_self_lt_mul_self (norm_nonneg _) hd
    rw [← pow_two, ← pow_two, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply,
      normSq_apply, sub_re, sub_im, hi] at hs
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hr hc.le, sq_nonneg w.re]
  exact Or.inr hi

theorem Hit.right (h : Hit v r w) (hp : plus v r = true) : w ∈ slitPlane := by
  simp only [plus,decide_eq_true_eq] at hp
  rcases hp with hp|hp|hp
  · exact slit (c:=v.center) (div_pos (by exact_mod_cast hp) scale_pos) (h.close.trans_lt h.clear)
  · exact Or.inr (h.above hp).ne'
  exact Or.inr (h.below hp).ne

theorem Hit.left (h : Hit v r w) (hp : minus v r = true) : -w ∈ slitPlane := by
  simp only [minus,decide_eq_true_eq] at hp
  rcases hp with hp|hp|hp
  · apply slit (c := -v.center)
    · rw [neg_re]
      exact neg_pos.mpr (div_neg_of_neg_of_pos (by exact_mod_cast hp) scale_pos)
    rw [neg_sub_neg, norm_sub_rev, norm_neg]
    exact h.close.trans_lt h.clear
  · exact Or.inr (neg_ne_zero.mpr (h.above hp).ne')
  exact Or.inr (neg_ne_zero.mpr (h.below hp).ne)

end Virial.Rect
