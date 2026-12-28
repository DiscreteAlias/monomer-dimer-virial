import Virial.RandomProduct

/-!
# Exponential and logarithm estimates in the weighted Newton norm

Only convergence on the finite grid is needed to pass a norm bound to
the limit. We compare Taylor partial sums with scalar majorants. The
logarithm estimate is linear in the norm of the perturbation.
-/

noncomputable section
open Finset Filter
open scoped Topology

namespace Virial.RandomMatching

theorem wt_const_eq (n : ℕ) (R c : ℝ) : wt n R (fun _ => c) = |c| := by
  induction n generalizing c with
  | zero => simp [wt, coeff, diff]
  | succ n ih =>
    have hd : diff 1 (fun _ => c) = fun _ => 0 := by
      funext i
      simp [diff_one]
    rw [wt_succ, hd, ih c, ih 0]
    simp

theorem wt_const_mul (n : ℕ) (R c : ℝ) (f : ℕ → ℝ) :
    wt n R (fun i => c * f i) = |c| * wt n R f := by
  unfold wt
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [coeff, diff_mul, abs_mul]
  ring

theorem wt_neg_eq (n : ℕ) (R : ℝ) (f : ℕ → ℝ) :
    wt n R (fun i => -f i) = wt n R f := by
  simpa only [neg_one_mul, abs_neg, abs_one, one_mul] using wt_const_mul n R (-1) f

theorem wt_div_const (n : ℕ) (R c : ℝ) (f : ℕ → ℝ) :
    wt n R (fun i => f i / c) = wt n R f / |c| := by
  have hd : (fun i => f i / c) = fun i => c⁻¹ * f i := by
    funext i
    rw [div_eq_mul_inv, mul_comm]
  rw [hd, wt_const_mul, abs_inv, div_eq_mul_inv, mul_comm]

theorem wt_pow_le (n : ℕ) {R : ℝ} (hR : 1 ≤ R) (f : ℕ → ℝ) (j : ℕ) :
    wt n R (fun i => (f i)^j) ≤ (wt n R f)^j := by
  induction j with
  | zero => simp [wt_const_eq]
  | succ j ih =>
    simp only [pow_succ]
    exact (wt_mul_le n hR (fun i => (f i)^j) f).trans
      (mul_le_mul_of_nonneg_right ih (wt_nonneg n (zero_le_one.trans hR) f))

/-- The norm bounds every evaluation, including at weight one. -/
theorem wt_eval_le {n i : ℕ} {R : ℝ} (hR : 1 ≤ R) (hi : i ≤ n) (f : ℕ → ℝ) :
    |f i| ≤ wt n R f := by
  have h0 : 0 ≤ R := zero_le_one.trans hR
  induction n generalizing i f with
  | zero =>
    have hi0 : i = 0 := by omega
    simp [hi0, wt, coeff, diff]
  | succ n ih =>
    cases i with
    | zero =>
      rw [wt_succ]
      exact (ih (i := 0) (f := f) (Nat.zero_le n)).trans (le_add_of_nonneg_right
        (mul_nonneg h0 (wt_nonneg n h0 (diff 1 f))))
    | succ i =>
      exact (ih (i := i) (f := fun j => f (j + 1)) (by omega)).trans (wt_translate_le n hR f)

/-- Pointwise convergence on `0,...,n` suffices for convergence of the norm. -/
theorem wt_tendsto_grid (n : ℕ) (R : ℝ) (u : ℕ → ℕ → ℝ) (f : ℕ → ℝ)
    (hu : ∀ i, i ≤ n → Tendsto (fun m => u m i) atTop (𝓝 (f i))) :
    Tendsto (fun m => wt n R (u m)) atTop (𝓝 (wt n R f)) := by
  induction n generalizing u f with
  | zero =>
    simpa [wt, coeff, diff, Real.norm_eq_abs] using (hu 0 le_rfl).norm
  | succ n ih =>
    have hd : ∀ i, i ≤ n → Tendsto (fun m => diff 1 (u m) i) atTop (𝓝 (diff 1 f i)) := by
      intro i hi
      simp only [diff_one]
      exact (hu (i + 1) (by omega)).sub (hu i (by omega))
    have hbase := ih u f (fun i hi => hu i (by omega))
    have hdiff := ih (fun m => diff 1 (u m)) (diff 1 f) hd
    simp only [wt_succ n R]
    have hconst : Tendsto (fun _ : ℕ => R) atTop (𝓝 R) := tendsto_const_nhds
    exact hbase.add (hconst.mul hdiff)

/-- Transfer a summable scalar majorant to a pointwise sum on the finite grid. -/
theorem wt_series_le (n : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (u : ℕ → ℕ → ℝ) (f : ℕ → ℝ) (v : ℕ → ℝ) (a : ℝ)
    (hu : ∀ i, i ≤ n → HasSum (fun j => u j i) (f i))
    (hv : HasSum v a) (hbound : ∀ j, wt n R (u j) ≤ v j) :
    wt n R f ≤ a := by
  let P (m i : ℕ) := ∑ j ∈ range m, u j i
  have hP : ∀ i, i ≤ n → Tendsto (fun m => P m i) atTop (𝓝 (f i)) :=
    fun i hi => (hu i hi).tendsto_sum_nat
  refine le_of_tendsto_of_tendsto' (wt_tendsto_grid n R P f hP) hv.tendsto_sum_nat ?_
  intro m
  change wt n R (P m) ≤ ∑ j ∈ range m, v j
  induction m with
  | zero => simp [P, wt_const_eq]
  | succ m ih =>
    have hs : P (m + 1) = (fun i => P m i + u m i) := by
      funext i
      exact Finset.sum_range_succ (fun j => u j i) m
    rw [hs, Finset.sum_range_succ]
    exact (wt_add_le n hR (P m) (u m)).trans (add_le_add ih (hbound m))

/-- Exponentiating the array costs at most the exponential of its norm. -/
theorem wt_exp_le (n : ℕ) {R : ℝ} (hR : 1 ≤ R) (f : ℕ → ℝ) :
    wt n R (fun i => Real.exp (f i)) ≤ Real.exp (wt n R f) := by
  have hexp (x : ℝ) : HasSum (fun j : ℕ => x^j / (j.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  refine wt_series_le n (zero_le_one.trans hR)
    (fun j i => (f i)^j / (j.factorial : ℝ)) (fun i => Real.exp (f i))
    (fun j => (wt n R f)^j / (j.factorial : ℝ)) (Real.exp (wt n R f))
    (fun i _ => hexp (f i)) (hexp (wt n R f)) ?_
  intro j
  rw [wt_div_const n R (j.factorial : ℝ) (fun i => (f i)^j),
    abs_of_nonneg (show 0 ≤ (j.factorial : ℝ) by positivity)]
  exact div_le_div_of_nonneg_right (wt_pow_le n hR f j) (by positivity)

/-- Each value lies in the convergence interval since its magnitude is at most one half. -/
theorem wt_log_one_sub_le (n : ℕ) {R : ℝ} (hR : 1 ≤ R) (f : ℕ → ℝ)
    (hf : wt n R f ≤ 1 / 2) :
    wt n R (fun i => Real.log (1 - f i)) ≤ 2 * wt n R f := by
  have h0 : 0 ≤ R := zero_le_one.trans hR
  have hw := wt_nonneg n h0 f
  rw [← wt_neg_eq n R (fun i => Real.log (1 - f i))]
  refine wt_series_le n h0
    (fun j i => (f i)^(j + 1) / ((j : ℝ) + 1)) (fun i => -Real.log (1 - f i))
    (fun j => ((1 : ℝ) / 2)^j * wt n R f) (2 * wt n R f)
    ?_ (hasSum_geometric_two.mul_right (wt n R f)) ?_
  · intro i hi
    have hfi : |f i| < 1 := lt_of_le_of_lt ((wt_eval_le hR hi f).trans hf) (by norm_num)
    simpa only [Nat.cast_add, Nat.cast_one] using Real.hasSum_pow_div_log_of_abs_lt_one hfi
  · intro j
    have hd : 1 ≤ (j : ℝ) + 1 := le_add_of_nonneg_left (by positivity)
    rw [wt_div_const n R ((j : ℝ) + 1) (fun i => (f i)^(j + 1)),
      abs_of_nonneg (zero_le_one.trans hd)]
    calc
      _ ≤ wt n R (fun i => (f i)^(j + 1)) := div_le_self (wt_nonneg n h0 _) hd
      _ ≤ (wt n R f)^(j + 1) := wt_pow_le n hR f _
      _ ≤ _ := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw hf j) hw

theorem wt_log_linear_le (n : ℕ) {R : ℝ} (hR : 1 ≤ R) (f : ℕ → ℝ)
    (hf : wt n R f ≤ 1 / 2) :
    wt n R (fun i => Real.log (1 + f i)) ≤ 2 * wt n R f := by
  have hn : wt n R (fun i => -f i) ≤ 1 / 2 := by rwa [wt_neg_eq]
  simpa only [sub_neg_eq_add, wt_neg_eq] using wt_log_one_sub_le n hR (fun i => -f i) hn

theorem wt_log_le (n : ℕ) {R : ℝ} (hR : 1 ≤ R) (f : ℕ → ℝ)
    (hf : wt n R f ≤ 1 / 2) :
    wt n R (fun i => Real.log (1 + f i)) ≤ 2 :=
  (wt_log_linear_le n hR f hf).trans (by linarith)

end Virial.RandomMatching
