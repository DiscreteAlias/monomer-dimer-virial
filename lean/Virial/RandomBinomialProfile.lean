import Virial.RandomVirialPoisson

/-!
# The binomial profile of the critical logarithmic coefficients

For degree r put a = √(r−1), p = a/(1+a), and ρ = r/(1+a). The
coefficient of order k induced by the j-th cycle term, after multiplying
by kρ^k, is j a^(−j) times the binomial (k,p) mass at j. This gives an
exact finite decomposition into a centered linear statistic, a correction
for the excluded double edge, and the higher powers in the logarithm.
-/

noncomputable section
open Finset
namespace Virial.RandomMatching.Profile

variable {r k j : ℕ}

def a (r : ℕ) : ℝ := Real.sqrt ((r:ℝ)-1)

def prob (r : ℕ) : ℝ := a r / (1 + a r)

theorem a_gt_one (hr : 3 ≤ r) : 1 < a r := by
  have h : (3:ℝ) ≤ r := by exact_mod_cast hr
  exact Real.lt_sqrt_of_sq_lt (by linarith)

theorem a_pos (hr : 3 ≤ r) : 0 < a r := zero_lt_one.trans (a_gt_one hr)

theorem a_sq (hr : 3 ≤ r) : a r ^ 2 = (r:ℝ)-1 := by
  have h : (3:ℝ) ≤ r := by exact_mod_cast hr
  exact Real.sq_sqrt (by linarith)

theorem prob_bounds (hr : 3 ≤ r) : 0 < prob r ∧ prob r < 1 := by
  have ha := a_pos hr
  unfold prob
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

def binomialMass (r k j : ℕ) : ℝ :=
  (k.choose j : ℝ) * a r ^ j / (1+a r)^k

theorem binomialMass_nonneg (r k j : ℕ) : 0 ≤ binomialMass r k j := by
  unfold binomialMass a
  positivity

theorem binomialMass_eq (r k j : ℕ) :
    binomialMass r k j =
      (k.choose j : ℝ) * prob r ^ j * (1 - prob r) ^ (k-j) := by
  by_cases hj : j ≤ k
  · have ha : 0 ≤ a r := Real.sqrt_nonneg _
    have hc : 1 - prob r = 1 / (1 + a r) := by
      unfold prob
      field_simp
      <;> ring
    rw [binomialMass, hc, prob, div_pow, div_pow, one_pow,
      ← mul_div_assoc (k.choose j : ℝ), div_mul_div_comm, mul_one, ← pow_add, Nat.add_sub_of_le hj]
  · simp [binomialMass, Nat.choose_eq_zero_of_lt (lt_of_not_ge hj)]

theorem binomialMass_total (r k : ℕ) :
    ∑ j ∈ range (k+1), binomialMass r k j = 1 := by
  have ha : 0 ≤ a r := Real.sqrt_nonneg _
  unfold binomialMass
  rw [← sum_div, div_eq_iff (by positivity), one_mul, add_comm (1:ℝ), add_pow]
  exact sum_congr rfl fun j _ => by rw [one_pow, mul_one, mul_comm]

def weight (r k j : ℕ) : ℝ := (j:ℝ) / a r ^ j * binomialMass r k j

theorem weight_nonneg (hr : 3 ≤ r) (k j : ℕ) : 0 ≤ weight r k j := by
  have ha := a_pos hr
  exact mul_nonneg (by positivity) (binomialMass_nonneg r k j)

theorem weight_eq (hr : 3 ≤ r) (k j : ℕ) :
    weight r k j = (j:ℝ) * k.choose j / (1+a r)^k := by
  have ha := a_pos hr
  unfold weight binomialMass
  field_simp

theorem critical_logPull (hr : 3 ≤ r) (k : ℕ) (L : ℕ → ℝ) :
    (k:ℝ) * criticalRadius r ^ k * logPull r L k =
      ∑ j ∈ range (k+1), weight r k j * L j := by
  cases k with
  | zero => simp [weight]
  | succ k =>
    have hp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have ha := a_pos hr
    have hρ : criticalRadius r = (r:ℝ)/(1+a r) := by
      rw [criticalRadius,latticeTheta,one_div,inv_div,a]
    have hz : weight r (k+1) 0 = 0 := by simp [weight]
    rw [logPull,mul_sum,sum_range_succ' (fun j => weight r (k+1) j * L j),
      hz, zero_mul, add_zero]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.succ_sub_one, ← mul_assoc, weight_eq hr, hρ, div_pow]
    apply congrArg (· * L (j+1))
    have hc : ((k+1:ℕ):ℝ) * k.choose j = ((j+1:ℕ):ℝ) * (k+1).choose (j+1) := by
      rw [mul_comm (↑(j+1:ℕ):ℝ)]
      exact_mod_cast Nat.add_one_mul_choose_eq k j
    rw [← hc]
    field_simp

/-- Center the coordinates at the means of the simple-graph Poisson law. -/
def linear (r k : ℕ) (z : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (k+1), weight r k j * (z j - Inventory.parameter r j)

/-- The centering correction and all powers of order at least two. -/
def correction (r : ℕ) (z : ℕ → ℝ) (j : ℕ) : ℝ :=
  (Inventory.parameter r j - center r j) +
    ∑ d ∈ range (j/2+1), cycleSign j d * z d

def remainder (r k : ℕ) (z : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (k+1), weight r k j * correction r z j

theorem critical_cycleTarget (hr : 3 ≤ r) (hk : 0 < k) (z : ℕ → ℝ) :
    criticalRadius r ^ k * cycleTarget r z k =
      (linear r k z + remainder r k z) / (k:ℝ) := by
  rw [eq_div_iff (by positivity), mul_comm _ (k:ℝ), ← mul_assoc, cycleTarget,
    critical_logPull hr, linear, remainder, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_add,cycleLog,correction]
  ring

theorem scaled_cycleTarget (hr : 3 ≤ r) (hk : 0 < k) (z : ℕ → ℝ) :
    (k:ℝ)^(3/4:ℝ) * criticalRadius r ^ k * cycleTarget r z k =
      (linear r k z + remainder r k z) / (k:ℝ)^(1/4:ℝ) := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have he : (k:ℝ)^(3/4:ℝ) * (k:ℝ)^(1/4:ℝ) = k := by
    rw [← Real.rpow_add hp,show (3/4:ℝ)+1/4 = 1 by norm_num,Real.rpow_one]
  rw [mul_assoc,critical_cycleTarget hr hk,eq_div_iff (by positivity),
    mul_right_comm,he,mul_div_cancel₀ _ hp.ne']

end Virial.RandomMatching.Profile
