import Virial.RandomCore

/-!
# Newton reconstruction and simultaneous bounds on finite differences

Apply the Gregory–Newton formula directly to the order-`k` difference.
The resulting sum starts at the `k`th Newton coefficient. Vandermonde's
identity bounds its kernel for large orders. For small orders, one term of
the binomial expansion of `R^(k+j)` gives a slightly sharper bound than
summing a differentiated geometric series.
-/

noncomputable section
open Finset

namespace Virial.RandomMatching

/-- Newton's shift formula, including the shift of the difference order. -/
theorem diff_newton (h : ℕ → ℝ) (i k : ℕ) :
    diff k h i = ∑ j ∈ range (i + 1), (i.choose j : ℝ) * diff (k + j) h 0 := by
  induction i generalizing k with
  | zero => simp
  | succ i ih =>
    calc
      diff k h (i + 1) = diff k h i + diff (k + 1) h i := by
        rw [diff]
        ring
      _ = _ := by
        rw [ih k, ih (k + 1)]
        have hs := (Finset.sum_choose_succ_mul (fun j _ => diff (k + j) h 0) i).symm
        refine Eq.trans ?_ hs
        congr 1
        refine sum_congr rfl fun j _ => ?_
        rw [show k + 1 + j = k + (j + 1) by omega]

/-- Recover an array on the full grid from its normalized Newton coefficients. -/
theorem newton_reconstruction {n i : ℕ} (hi : i ≤ n) (h : ℕ → ℝ) :
    h i = ∑ j ∈ range (n + 1), coeff n h j * B n j i := by
  calc
    h i = ∑ j ∈ range (i + 1), (i.choose j : ℝ) * diff j h 0 := by
      simpa only [diff, Nat.zero_add] using diff_newton h i 0
    _ = ∑ j ∈ range (i + 1), coeff n h j * B n j i := by
      refine sum_congr rfl fun j hj => ?_
      have hjn : j ≤ n := (mem_range_succ_iff.mp hj).trans hi
      have hn : (n.choose j : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hjn
      rw [coeff, B]
      field_simp
    _ = _ := by
      refine sum_subset (range_mono (by omega : i + 1 ≤ n + 1)) ?_
      intro j _ hj
      have hij : i < j := by rw [mem_range] at hj; omega
      simp [B, Nat.choose_eq_zero_of_lt hij]

private theorem wt_shift_le {n i k : ℕ} {R : ℝ} (hR : 1 < R) (hik : i + k ≤ n)
    (h : ℕ → ℝ) :
    (∑ j ∈ range (i + 1), R^(k + j) * |coeff n h (k + j)|) ≤ wt n R h := by
  let g (j : ℕ) := R^j * |coeff n h j|
  have hg : ∀ j, 0 ≤ g j := fun j =>
    mul_nonneg (pow_nonneg (zero_le_one.trans hR.le) _) (abs_nonneg _)
  change (∑ j ∈ range (i + 1), g (k + j)) ≤ ∑ j ∈ range (n + 1), g j
  calc
    _ ≤ ∑ j ∈ range (k + (i + 1)), g j := by
      rw [sum_range_add g k (i + 1)]
      exact le_add_of_nonneg_left (sum_nonneg fun j _ => hg j)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (range_mono (by omega : k + (i + 1) ≤ n + 1)) (fun j _ _ => hg j)

/-- Any nonnegative multiplier satisfying the pointwise kernel bound gives a norm bound. -/
theorem wt_kernel {n i k : ℕ} {R A : ℝ} (hR : 1 < R) (hik : i + k ≤ n)
    (h : ℕ → ℝ) (hA : 0 ≤ A)
    (hker : ∀ j : ℕ, A * (i.choose j : ℝ) ≤ R^(k + j) * (n.choose (k + j) : ℝ)) :
    A * |diff k h i| ≤ wt n R h := by
  rw [diff_newton h i k]
  calc
    _ ≤ A * ∑ j ∈ range (i + 1), |(i.choose j : ℝ) * diff (k + j) h 0| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hA
    _ ≤ ∑ j ∈ range (i + 1), R^(k + j) * |coeff n h (k + j)| := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun j _ => ?_
      have hi : 0 ≤ (i.choose j : ℝ) := by positivity
      have hn : 0 ≤ (n.choose (k + j) : ℝ) := by positivity
      rw [coeff, abs_mul, abs_mul, abs_of_nonneg hi, abs_of_nonneg hn,
        ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hker j) (abs_nonneg _)
    _ ≤ _ := wt_shift_le hR hik h

/-- A single term of Vandermonde's identity. -/
theorem newton_choose_split {n i : ℕ} (hi : i ≤ n) (k j : ℕ) :
    (n - i).choose k * i.choose j ≤ n.choose (k + j) := by
  calc
    _ ≤ ∑ p ∈ antidiagonal (k + j), (n - i).choose p.1 * i.choose p.2 :=
      Finset.single_le_sum (f := fun p : ℕ × ℕ => (n - i).choose p.1 * i.choose p.2)
        (fun _ _ => Nat.zero_le _) (show (k, j) ∈ antidiagonal (k + j) by simp)
    _ = _ := by rw [← Nat.add_choose_eq, Nat.sub_add_cancel hi]

/-- The high-order estimate stays valid at the last possible position. -/
theorem wt_high {n i k : ℕ} {R : ℝ} (hR : 1 < R) (hik : i + k ≤ n) (h : ℕ → ℝ) :
    ((n - i).choose k : ℝ) * |diff k h i| ≤ wt n R h / R^k := by
  have hpos : 0 < R := zero_lt_one.trans hR
  rw [le_div_iff₀ (pow_pos hpos k), mul_comm _ (R^k), ← mul_assoc]
  refine wt_kernel hR hik h (by positivity) ?_
  intro j
  rw [mul_assoc]
  have hsplit : ((n - i).choose k : ℝ) * (i.choose j : ℝ) ≤ (n.choose (k + j) : ℝ) := by
    exact_mod_cast newton_choose_split (show i ≤ n by omega) k j
  exact mul_le_mul (pow_le_pow_right₀ hR.le (Nat.le_add_right k j)) hsplit
    (by positivity) (by positivity)

/-- One term suffices in the binomial expansion of `((R-1)+1)^(k+j)`. -/
theorem newton_choose_pow_le {R : ℝ} (hR : 1 < R) (k j : ℕ) :
    (R - 1)^k * ((k + j).choose k : ℝ) ≤ R^(k + j) := by
  have hp : 0 ≤ R - 1 := sub_nonneg.mpr hR.le
  calc
    _ = (R - 1)^k * (1 : ℝ)^(k + j - k) * ((k + j).choose k : ℝ) := by
      rw [one_pow, mul_one]
    _ ≤ ∑ t ∈ range (k + j + 1),
          (R - 1)^t * (1 : ℝ)^(k + j - t) * ((k + j).choose t : ℝ) :=
      Finset.single_le_sum
        (f := fun t : ℕ => (R - 1)^t * (1 : ℝ)^(k + j - t) * ((k + j).choose t : ℝ))
        (fun _ _ => by positivity) (show k ∈ range (k + j + 1) by rw [mem_range]; omega)
    _ = _ := by rw [← add_pow, sub_add_cancel]

/-- Scaled low-order estimate before cancellation of factorials. -/
theorem wt_low_scaled {n i k : ℕ} {R : ℝ} (hR : 1 < R) (hik : i + k ≤ n)
    (h : ℕ → ℝ) :
    (R - 1)^k * (n.choose k : ℝ) * |diff k h i| ≤ wt n R h := by
  have hp : 0 < R - 1 := sub_pos.mpr hR
  refine wt_kernel hR hik h (by positivity) ?_
  intro j
  have hnat : n.choose k * i.choose j ≤ n.choose (k + j) * (k + j).choose k := by
    rw [Nat.choose_mul (Nat.le_add_right k j), show k + j - k = j by omega]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_choose j (by omega))
  have hm : (n.choose k : ℝ) * (i.choose j : ℝ) ≤
      (n.choose (k + j) : ℝ) * ((k + j).choose k : ℝ) := by exact_mod_cast hnat
  calc
    _ ≤ (R - 1)^k * ((n.choose (k + j) : ℝ) * ((k + j).choose k : ℝ)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hm (pow_nonneg hp.le _)
    _ = (R - 1)^k * ((k + j).choose k : ℝ) * (n.choose (k + j) : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (newton_choose_pow_le hR k j) (by positivity)

/-- Finite low-order bound with no summability assumption and no loss at `i + k = n`. -/
theorem wt_low_sharp {n i k : ℕ} {R : ℝ} (hR : 1 < R) (hik : i + k ≤ n)
    (h : ℕ → ℝ) :
    |diff k h i| ≤ ((k.factorial : ℝ) / (R - 1)^k) * wt n R h / (n.descFactorial k : ℝ) := by
  have hk : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hn : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (show k ≤ n by omega)
  have hp : 0 < (R - 1)^k := pow_pos (sub_pos.mpr hR) _
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    le_div_iff₀ (mul_pos hk hn), div_mul_eq_mul_div₀, le_div_iff₀ hp]
  calc
    _ = (k.factorial : ℝ) * ((R - 1)^k * (n.choose k : ℝ) * |diff k h i|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (wt_low_scaled hR hik h) hk.le

end Virial.RandomMatching
