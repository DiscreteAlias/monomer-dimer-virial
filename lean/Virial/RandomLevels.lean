import Virial.RandomFunctions

/-!
# Endpoint-normalized levels

A level consists of one normalized Newton basis vector and a product of
resolvents. Each resolvent is estimated by a scalar geometric series
whose ratio is less than one on the entire grid, including its endpoint.
-/

noncomputable section
open Finset

namespace Virial.RandomMatching

/-- The level function normalized to have value one at the right endpoint. -/
def level (n j : ℕ) (q : ℝ) (i : ℕ) : ℝ :=
  B n j i * ∏ l ∈ range j,
    ((1 - (n : ℝ) / ((q + 1) * n - l)) / (1 - (i : ℝ) / ((q + 1) * n - l)))

private theorem level_const_diff (k i : ℕ) :
    diff (k + 1) (fun _ => 1) i = 0 := by
  induction k generalizing i with
  | zero => simp [diff]
  | succ k ih => rw [diff, ih, ih, sub_self]

/-- Binomial polynomials are dual to the differences at the origin. -/
theorem diff_choose_at_zero (j k : ℕ) :
    diff k (fun i => (i.choose j : ℝ)) 0 = if j = k then 1 else 0 := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => simp [diff]
    | succ k => simpa using level_const_diff k 0
  | succ j ih =>
    cases k with
    | zero => simp [diff]
    | succ k =>
      have hs : diff 1 (fun i => (i.choose (j + 1) : ℝ)) =
          fun i => (i.choose j : ℝ) := by
        funext i
        simp [diff_one, Nat.choose]
      rw [diff_succ_left, hs, ih]
      simp

/-- The norm of a basis vector is precisely the weight of its index. -/
theorem wt_B {n j : ℕ} (hj : j ≤ n) (S : ℝ) : wt n S (B n j) = S^j := by
  have hc : 0 < (n.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have he : wt n S (fun i => (i.choose j : ℝ)) = S^j * (n.choose j : ℝ) := by
    unfold wt
    rw [sum_eq_single_of_mem j (mem_range_succ_iff.mpr hj)]
    · rw [coeff, diff_choose_at_zero, if_pos rfl, mul_one, abs_of_pos hc]
    · intro k _ hne
      rw [coeff, diff_choose_at_zero, if_neg (Ne.symm hne), mul_zero, abs_zero, mul_zero]
  change wt n S (fun i => (i.choose j : ℝ) / (n.choose j : ℝ)) = _
  rw [wt_div_const n S (n.choose j : ℝ) (fun i => (i.choose j : ℝ)), he,
    abs_of_pos hc, div_eq_iff hc.ne']

/-- Geometric series in a nonnegative array with norm strictly below one. -/
theorem wt_resolvent_le (n : ℕ) {S : ℝ} (hS : 1 ≤ S) (g : ℕ → ℝ)
    (hg : ∀ i, i ≤ n → 0 ≤ g i) (hsmall : wt n S g < 1) :
    wt n S (fun i => (1 - g i)⁻¹) ≤ (1 - wt n S g)⁻¹ := by
  have h0 := zero_le_one.trans hS
  refine wt_series_le n h0 (fun k i => (g i)^k) (fun i => (1 - g i)⁻¹)
    (fun k => (wt n S g)^k) ((1 - wt n S g)⁻¹) ?_
    (hasSum_geometric_of_lt_one (wt_nonneg n h0 g) hsmall) (wt_pow_le n hS g)
  intro i hi
  exact hasSum_geometric_of_lt_one (hg i hi)
    (lt_of_le_of_lt ((le_abs_self (g i)).trans (wt_eval_le hS hi g)) hsmall)

/-- A single factor of a level, with `D` standing for `(q + 1)n - l`. -/
theorem wt_level_factor {n : ℕ} {q S D : ℝ} (hn : 0 < n) (hq : 2 ≤ q)
    (hS : 1 ≤ S) (hs : S < q) (hD : q * n ≤ D) :
    wt n S (fun i => (1 - (n : ℝ) / D) / (1 - (i : ℝ) / D)) ≤ (q - 1) / (q - S) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < D := lt_of_lt_of_le (mul_pos (by linarith : 0 < q) hn') hD
  let t := (n : ℝ) / D
  let g := fun i : ℕ => (i : ℝ) / D
  have ht : 0 < t := div_pos hn' hpos
  have hqt : q * t ≤ 1 := by
    dsimp [t]
    rw [← mul_div_assoc, div_le_one hpos]
    exact hD
  have hts : t * S < 1 := by
    rw [mul_comm]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hs ht) hqt
  have ht1 : 0 ≤ 1 - t :=
    sub_nonneg.mpr ((le_mul_of_one_le_right ht.le hS).trans hts.le)
  have hw : wt n S g = t * S := by
    have he : g = fun i => t * B n 1 i := by
      funext i
      simp only [g, t, B, Nat.choose_one_right]
      field_simp <;> ring
    rw [he, wt_const_mul, wt_B (show 1 ≤ n from hn), pow_one, abs_of_pos ht]
  have hres : wt n S (fun i => (1 - g i)⁻¹) ≤ (1 - t * S)⁻¹ := by
    rw [← hw]
    exact wt_resolvent_le n hS g (fun i _ => div_nonneg (Nat.cast_nonneg i) hpos.le)
      (by rw [hw]; exact hts)
  change wt n S (fun i => (1 - t) / (1 - g i)) ≤ _
  calc
    _ = (1 - t) * wt n S (fun i => (1 - g i)⁻¹) := by
      simp only [div_eq_mul_inv]
      rw [wt_const_mul, abs_of_nonneg ht1]
    _ ≤ (1 - t) * (1 - t * S)⁻¹ := mul_le_mul_of_nonneg_left hres ht1
    _ = (1 - t) / (1 - t * S) := (div_eq_mul_inv _ _).symm
    _ ≤ _ := by
      rw [div_le_div_iff₀ (sub_pos.mpr hts) (sub_pos.mpr hs)]
      apply sub_nonneg.mp
      have hc := mul_nonneg (sub_nonneg.mpr hS) (sub_nonneg.mpr hqt)
      convert hc using 1 <;> ring

theorem wt_prod_range_le {n j : ℕ} {S C : ℝ} (hS : 1 ≤ S) (hC : 0 ≤ C)
    (f : ℕ → ℕ → ℝ) (hf : ∀ l, l < j → wt n S (f l) ≤ C) :
    wt n S (fun i => ∏ l ∈ range j, f l i) ≤ C^j := by
  induction j with
  | zero => simp [wt_const_eq]
  | succ j ih =>
    simp only [prod_range_succ, pow_succ]
    exact (wt_mul_le n hS (fun i => ∏ l ∈ range j, f l i) (f j)).trans
      (mul_le_mul (ih (fun l hl => hf l (by omega))) (hf j (by omega))
        (wt_nonneg n (zero_le_one.trans hS) (f j)) (pow_nonneg hC _))

/-- Uniformly over all levels, with the final level included. -/
theorem wt_level {n j : ℕ} {q S : ℝ} (hn : 0 < n) (hj : j ≤ n)
    (hq : 2 ≤ q) (hS : 1 ≤ S) (hs : S < q) :
    wt n S (level n j q) ≤ (S * (q - 1) / (q - S))^j := by
  let f (l i : ℕ) :=
    (1 - (n : ℝ) / ((q + 1) * n - l)) / (1 - (i : ℝ) / ((q + 1) * n - l))
  have hC : 0 ≤ (q - 1) / (q - S) := div_nonneg (by linarith) (sub_nonneg.mpr hs.le)
  have hf : ∀ l, l < j → wt n S (f l) ≤ (q - 1) / (q - S) := by
    intro l hl
    have hl' : (l : ℝ) ≤ n := by exact_mod_cast (show l ≤ n by omega)
    exact wt_level_factor (D := (q + 1) * n - l) hn hq hS hs (by rw [add_mul, one_mul]; linarith)
  change wt n S (fun i => B n j i * ∏ l ∈ range j, f l i) ≤ _
  calc
    _ ≤ wt n S (B n j) * wt n S (fun i => ∏ l ∈ range j, f l i) :=
      wt_mul_le n hS (B n j) (fun i => ∏ l ∈ range j, f l i)
    _ ≤ S^j * ((q - 1) / (q - S))^j := by
      rw [wt_B hj]
      exact mul_le_mul_of_nonneg_left (wt_prod_range_le hS hC f hf)
        (pow_nonneg (zero_le_one.trans hS) _)
    _ = _ := by rw [← mul_pow, mul_div_assoc]


private theorem level_falling_prod {a j : ℕ} (hj : j ≤ a) :
    (∏ l ∈ range j, ((a : ℝ) - l)) = (a.descFactorial j : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ, ih (by omega), Nat.descFactorial_succ, Nat.cast_mul,
      Nat.cast_sub (show j ≤ a by omega), mul_comm]

private theorem level_factor_cast {n q i l : ℕ} (hl : l < n) (hi : i ≤ n) (hq : 2 ≤ q) :
    (1 - (n : ℝ) / (((q : ℝ) + 1) * n - l)) /
      (1 - (i : ℝ) / (((q : ℝ) + 1) * n - l)) =
    (((q * n : ℕ) : ℝ) - l) / ((((q + 1) * n - i : ℕ) : ℝ) - l) := by
  let D := ((q : ℝ) + 1) * n - l
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl' : (l : ℝ) < n := by exact_mod_cast hl
  have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hid : (i : ℝ) < D := by
    dsimp [D]
    rw [add_mul, one_mul]
    linarith [mul_le_mul_of_nonneg_right hq' hn'.le]
  have hd : 0 < D := lt_of_le_of_lt (Nat.cast_nonneg i) hid
  have hden : 0 < 1 - (i : ℝ) / D := sub_pos.mpr ((div_lt_one hd).mpr hid)
  have hnat : i ≤ (q + 1) * n := by rw [Nat.add_mul, one_mul]; omega
  calc
    _ = (D - n) / (D - i) := by
      change (1 - (n : ℝ) / D) / (1 - (i : ℝ) / D) = _
      rw [div_eq_div_iff hden.ne' (sub_pos.mpr hid).ne']
      field_simp <;> ring
    _ = _ := by
      dsimp [D]
      rw [Nat.cast_mul, Nat.cast_sub hnat, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have htop : ((q : ℝ) + 1) * n - l - n = (q : ℝ) * n - l := by ring
      have hbot : ((q : ℝ) + 1) * n - l - i = ((q : ℝ) + 1) * n - i - l := by ring
      rw [htop, hbot]

/-- For integral degree, the product is the ratio of the two binomial levels. -/
theorem level_eq_choose {n q i j : ℕ} (hj : j ≤ n) (hi : i ≤ n) (hq : 2 ≤ q) :
    level n j q i =
      ((i.choose j : ℝ) / ((q + 1) * n - i).choose j) /
      ((n.choose j : ℝ) / (q * n).choose j) := by
  have hqn : n ≤ q * n := by
    simpa only [one_mul] using Nat.mul_le_mul_right n (show 1 ≤ q by omega)
  have hc : q * n ≤ (q + 1) * n - i := by rw [Nat.add_mul, one_mul]; omega
  have h₁ := hj.trans hqn
  have h₂ := h₁.trans hc
  have he : (∏ l ∈ range j, ((1 - (n : ℝ) / (((q : ℝ) + 1) * n - l)) /
      (1 - (i : ℝ) / (((q : ℝ) + 1) * n - l)))) =
      ∏ l ∈ range j, (((q * n : ℕ) : ℝ) - l) / ((((q + 1) * n - i : ℕ) : ℝ) - l) := by
    refine prod_congr rfl fun l hl => ?_
    exact level_factor_cast (lt_of_lt_of_le (mem_range.mp hl) hj) hi hq
  have hjp : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hnp : 0 < (n.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have hqp : 0 < ((q * n).choose j : ℝ) := by exact_mod_cast Nat.choose_pos h₁
  have hcp : 0 < (((q + 1) * n - i).choose j : ℝ) := by exact_mod_cast Nat.choose_pos h₂
  rw [level, B, he, Finset.prod_div_distrib, level_falling_prod h₁, level_falling_prod h₂,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, Nat.cast_mul]
  field_simp <;> ring

end Virial.RandomMatching
