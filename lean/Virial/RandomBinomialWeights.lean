import Virial.RandomBinomialProfile

/-!
# Normalized weights and their variance sum

At the k^(3/4) scaling the largest coefficient tends uniformly to zero.
The sum of squared coefficients times their Poisson parameters reduces
exactly to a weighted sum of squared binomial masses at even lengths.
-/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Profile

variable {r k : ℕ}

def scaledWeight (r k j : ℕ) : ℝ := weight r k j / (k:ℝ)^(1/4:ℝ)

theorem scaled_linear (r k : ℕ) (z : ℕ → ℝ) :
    linear r k z / (k:ℝ)^(1/4:ℝ) =
      ∑ j ∈ range (k+1), scaledWeight r k j * (z j - Inventory.parameter r j) := by
  simp only [linear,scaledWeight,sum_div,div_mul_eq_mul_div]

theorem binomialMass_le_one (r k j : ℕ) : binomialMass r k j ≤ 1 := by
  by_cases h : j ≤ k
  · exact (single_le_sum (f := binomialMass r k) (fun i _ => binomialMass_nonneg r k i)
      (mem_range_succ_iff.mpr h)).trans_eq (binomialMass_total r k)
  · simp [binomialMass,Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

private theorem length_bound (hr : 3 ≤ r) (j : ℕ) : (j:ℝ) ≤ 2 * a r ^ j := by
  have h : (3:ℝ) ≤ r := by exact_mod_cast hr
  have ha : (7/5:ℝ) ≤ a r := le_of_lt (Real.lt_sqrt_of_sq_lt (by linarith))
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Nat.cast_succ,pow_succ]
    by_cases hj : j = 0
    · rw [hj,Nat.cast_zero,pow_zero]
      linarith
    have hp : (7/5:ℝ) ≤ a r ^ j := ha.trans (by
      simpa using pow_le_pow_right₀ (a_gt_one hr).le (show 1 ≤ j by omega))
    have hu := mul_le_mul (show (2/5:ℝ) ≤ a r - 1 by linarith) hp
      (by norm_num) (by linarith)
    linarith only [hu,ih]

theorem scaledWeight_le (hr : 3 ≤ r) (k j : ℕ) :
    |scaledWeight r k j| ≤ 2 / (k:ℝ)^(1/4:ℝ) := by
  have ha := a_pos hr
  rw [scaledWeight,abs_div,abs_of_nonneg (weight_nonneg hr _ _),abs_of_nonneg (by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (mul_le_of_le_one_right (by positivity) (binomialMass_le_one r k j)).trans
    ((div_le_iff₀ (by positivity)).mpr (length_bound hr j))

/-- The choice of index may depend on k, including a maximizing index. -/
theorem scaledWeight_tendsto (hr : 3 ≤ r) (j : ℕ → ℕ) :
    Tendsto (fun k => scaledWeight r k (j k)) atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℕ => 2 / (k:ℝ)^(1/4:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · exact fun k => div_nonneg (weight_nonneg hr _ _) (by positivity)
  · exact fun k => (le_abs_self _).trans (scaledWeight_le hr _ _)

theorem weight_variance (hr : 3 ≤ r) (k j : ℕ) :
    weight r k j ^ 2 * Inventory.parameter r j =
      if 4 ≤ j ∧ Even j then (j:ℝ) * binomialMass r k j ^ 2 else 0 := by
  rw [Inventory.parameter]
  split
  · rename_i h
    have hj : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have ha := a_pos hr
    have he : ((r:ℝ)-1)^j = (a r ^ j)^2 := by
      rw [← a_sq hr,← pow_mul,Nat.mul_comm 2 j,pow_mul]
    rw [weight,he]
    field_simp
  · rw [mul_zero]

theorem scaled_variance (hr : 3 ≤ r) (hk : 0 < k) :
    (∑ j ∈ range (k+1), scaledWeight r k j ^ 2 * Inventory.parameter r j) =
      (∑ j ∈ (range (k+1)).filter (fun j => 4 ≤ j ∧ Even j),
        (j:ℝ) * binomialMass r k j ^ 2) / Real.sqrt k := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have he : ((k:ℝ)^(1/4:ℝ))^2 = Real.sqrt k := by
    rw [sq,← Real.rpow_add hp,Real.sqrt_eq_rpow,show (1/4:ℝ)+1/4 = 1/2 by norm_num]
  rw [sum_filter,sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [scaledWeight,div_pow,he,div_mul_eq_mul_div,weight_variance hr]

end Virial.RandomMatching.Profile
