import Virial.RandomProduct

/-!
An exact finite cutoff for the logarithm argument.
If the first m+1 grid values of G are 1, the Newton coefficients of G-1
vanish through degree m. Changing the weight from S to R then saves (R/S)^m.
-/

noncomputable section
open Finset

namespace Virial.RandomMatching

/-- Truncate the Newton expansion, retaining terms through degree m. -/
def truncNewton (m : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range (m+1), (i.choose j : ℝ) * diff j f 0

theorem truncNewton_eval {m i : ℕ} (hi : i ≤ m) (f : ℕ → ℝ) :
    truncNewton m f i = f i := by
  have he : f i = ∑ j ∈ range (i+1), (i.choose j : ℝ) * diff j f 0 := by
    simpa only [diff, Nat.zero_add] using diff_newton f i 0
  refine Eq.trans ?_ he.symm
  symm
  refine sum_subset (range_mono (Nat.succ_le_succ hi)) ?_
  intro j _ hj
  have hij : i < j := by rw [mem_range] at hj; omega
  simp [Nat.choose_eq_zero_of_lt hij]

private theorem constant_diff_one (k i : ℕ) (hk : 0 < k) :
    diff k (fun _ => (1 : ℝ)) i = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    clear hk
    induction k generalizing i with
    | zero => simp [diff]
    | succ k ih => rw [diff, ih, ih, sub_self]

theorem weighted_tail {n m : ℕ} {R S : ℝ} (hR : 1 ≤ R) (hS : R < S)
    (G : ℕ → ℝ) (hG : ∀ i, i ≤ m → G i = 1) :
    wt n R (fun i => G i - 1) ≤ (R/S)^m * wt n S G := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hs := hr.trans hS
  unfold wt
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : j ≤ m
  · have hz : diff j G 0 = diff j (fun _ => 1) 0 :=
      diff_congr (fun t _ ht => hG t (by omega))
    rw [coeff, diff_sub, hz, sub_self, mul_zero, abs_zero, mul_zero]
    positivity
  · have he : coeff n (fun i => G i - 1) j = coeff n G j := by
      rw [coeff, diff_sub, constant_diff_one j 0 (by omega), sub_zero, coeff]
    rw [he, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc
      R^j = (R/S)^j * S^j := by rw [div_pow, div_mul_cancel₀ _ (pow_pos hs j).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (div_nonneg hr.le hs.le)
          ((div_le_one hs).mpr hS.le) (by omega)) (pow_nonneg hs.le _)

theorem wt_change_weight (n : ℕ) {R S : ℝ} (hr : 0 ≤ R) (h : R ≤ S) (f : ℕ → ℝ) :
    wt n R f ≤ wt n S f := by
  unfold wt
  refine sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr h j) (abs_nonneg _)

end Virial.RandomMatching

namespace Virial.RandomMatching

private theorem choose_vanish (i j k : ℕ) (hj : j < k) :
    diff k (fun s => (s.choose j : ℝ)) i = 0 := by
  induction j generalizing k with
  | zero =>
    simpa only [Nat.choose_zero_right, Nat.cast_one] using constant_diff_one k i hj
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [diff_succ_left]
      have hs : diff 1 (fun s => (s.choose (j+1) : ℝ)) =
          fun s => (s.choose j : ℝ) := by
        funext s
        simp [diff_one, Nat.choose]
      rw [hs]
      exact ih k (by omega)

theorem truncNewton_vanish (m : ℕ) (f : ℕ → ℝ) {k : ℕ} (hk : m < k) :
    diff k (truncNewton m f) 0 = 0 := by
  have h : ∀ p : ℕ, p ≤ k →
      diff k (fun i => ∑ j ∈ range p, (i.choose j : ℝ) * diff j f 0) 0 = 0 := by
    intro p
    induction p with
    | zero =>
      intro _
      have hz := diff_mul k 0 (fun _ => 1) 0
      simpa using hz
    | succ p ih =>
      intro hp
      simp only [sum_range_succ]
      rw [diff_add, ih (by omega), zero_add]
      simp_rw [mul_comm _ (diff p f 0)]
      rw [diff_mul, choose_vanish _ _ _ hp, mul_zero]
  exact h _ hk

theorem wt_truncNewton {n m : ℕ} (hm : m ≤ n) (R : ℝ) (f : ℕ → ℝ) :
    wt n R (truncNewton m f) = ∑ j ∈ range (m+1), R^j * |coeff n f j| := by
  unfold wt
  symm
  calc
    _ = ∑ j ∈ range (m+1), R^j * |coeff n (truncNewton m f) j| := by
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range_succ_iff.mp hj
      have he : diff j (truncNewton m f) 0 = diff j f 0 :=
        diff_congr fun t _ ht => truncNewton_eval (by omega) f
      rw [coeff, coeff, he]
    _ = _ := by
      refine sum_subset (range_mono (Nat.succ_le_succ hm)) ?_
      intro j _ hj
      rw [mem_range] at hj
      rw [coeff, truncNewton_vanish m f (by omega), mul_zero, abs_zero, mul_zero]

end Virial.RandomMatching
