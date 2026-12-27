import Virial.RandomNewton

/-!
# Submultiplicativity of the weighted Newton norm

Pascal's identity expresses the norm on a longer grid as the norm on
the shorter grid plus the weighted norm of the first difference.
When `1 ≤ R`, translation by one site is therefore a contraction from the
longer grid to the shorter one. The discrete product rule then proves the
product estimate by induction on the grid length.
-/

noncomputable section
open Finset

namespace Virial.RandomMatching

theorem wt_eq_sum_choose (n : ℕ) (R : ℝ) (h : ℕ → ℝ) :
    wt n R h = ∑ j ∈ range (n + 1), (n.choose j : ℝ) * (R^j * |diff j h 0|) := by
  unfold wt
  refine sum_congr rfl fun j _ => ?_
  rw [coeff, abs_mul, abs_of_nonneg (show 0 ≤ (n.choose j : ℝ) by positivity)]
  ring

/-- Pascal's identity in norm form. -/
theorem wt_succ (n : ℕ) (R : ℝ) (h : ℕ → ℝ) :
    wt (n + 1) R h = wt n R h + R * wt n R (diff 1 h) := by
  simp only [wt_eq_sum_choose]
  refine (Finset.sum_choose_succ_mul (fun j _ => R^j * |diff j h 0|) n).trans ?_
  rw [Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [pow_succ, diff_succ_left j h 0]
  ring

theorem wt_add_le (n : ℕ) {R : ℝ} (hR : 0 ≤ R) (f g : ℕ → ℝ) :
    wt n R (fun i => f i + g i) ≤ wt n R f + wt n R g := by
  unfold wt
  rw [← Finset.sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have hc : coeff n (fun i => f i + g i) j = coeff n f j + coeff n g j := by
    unfold coeff
    rw [diff_add, mul_add]
  rw [hc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg hR j)

/-- Dropping the initial value and shifting the remaining grid costs no norm. -/
theorem wt_translate_le (n : ℕ) {R : ℝ} (hR : 1 ≤ R) (g : ℕ → ℝ) :
    wt n R (fun i => g (i + 1)) ≤ wt (n + 1) R g := by
  have h0 : 0 ≤ R := zero_le_one.trans hR
  have hs : (fun i => g (i + 1)) = (fun i => g i + diff 1 g i) := by
    funext i
    rw [diff_one]
    ring
  rw [hs, wt_succ]
  exact (wt_add_le n h0 g (diff 1 g)).trans
    (add_le_add le_rfl (le_mul_of_one_le_left (wt_nonneg n h0 (diff 1 g)) hR))

/-- Pointwise multiplication is submultiplicative in the normalized Newton norm. -/
theorem wt_mul_le (n : ℕ) {R : ℝ} (hR : 1 ≤ R) (f g : ℕ → ℝ) :
    wt n R (fun i => f i * g i) ≤ wt n R f * wt n R g := by
  have h0 : 0 ≤ R := zero_le_one.trans hR
  induction n generalizing f g with
  | zero => simp [wt, coeff, diff, abs_mul]
  | succ n ih =>
    let s : ℕ → ℝ := fun i => g (i + 1)
    have hd : diff 1 (fun i => f i * g i) =
        fun i => f i * diff 1 g i + diff 1 f i * s i := by
      funext i
      simp only [diff_one, s]
      ring
    have hs : wt n R s ≤ wt (n + 1) R g := wt_translate_le n hR g
    have hprod : wt n R (diff 1 (fun i => f i * g i)) ≤
        wt n R f * wt n R (diff 1 g) + wt n R (diff 1 f) * wt (n + 1) R g := by
      rw [hd]
      refine (wt_add_le n h0 (fun i => f i * diff 1 g i) (fun i => diff 1 f i * s i)).trans ?_
      exact add_le_add (ih f (diff 1 g)) ((ih (diff 1 f) s).trans
        (mul_le_mul_of_nonneg_left hs (wt_nonneg n h0 (diff 1 f))))
    rw [wt_succ n R (fun i => f i * g i)]
    refine (add_le_add (ih f g) (mul_le_mul_of_nonneg_left hprod h0)).trans_eq ?_
    rw [wt_succ n R f, wt_succ n R g]
    ring

end Virial.RandomMatching
