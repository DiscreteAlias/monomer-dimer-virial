import Virial.RandomLoopIdentity

/-!
# Inverting one matching count

A formal derivative cancels each column below the requested order.
-/
noncomputable section
open Finset
open PowerSeries (C X derivative)
namespace Virial.RandomMatching.Inverse

abbrev PS := PowerSeries ℝ
def minus (q : ℝ) : PS := 1 - C q * X
def plus (q : ℝ) : PS := 1 + C q * X

def core (q : ℝ) (a v : ℕ) : PS :=
  ((minus q)⁻¹)^a * ((1 + X : PS)⁻¹)^v

def extractor (n r k : ℕ) : PS :=
  plus ((r : ℝ)-1) * core ((r : ℝ)-1) (2*(n-k)+1) ((r-2)*n)

def weight (n r k h : ℕ) : ℝ := PowerSeries.coeff h (extractor n r k)

theorem minus_unit (q : ℝ) : (minus q)⁻¹ * minus q = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp [minus])

theorem deriv_minus (q : ℝ) : derivative ℝ (minus q) = -C q := by
  rw [minus, map_sub (derivative ℝ), (derivative ℝ).map_one_eq_zero,
    (derivative ℝ).leibniz, PowerSeries.derivative_C, PowerSeries.derivative_X]
  simp

theorem deriv_minus_pow (q : ℝ) (i : ℕ) :
    derivative ℝ (minus q ^ (i+1)) = -C ((i+1 : ℝ) * q) * minus q ^ i := by
  induction i with
  | zero => simp [deriv_minus]
  | succ i ih =>
    rw [pow_succ (minus q) (i+1), (derivative ℝ).leibniz, ih, deriv_minus, pow_succ]
    simp only [smul_eq_mul, Nat.cast_succ, map_mul, map_add, map_one]
    ring

/-- The central coefficient of (1+qX)(1-qX)^(2j+1) vanishes. -/
theorem central_zero (q : ℝ) (j : ℕ) :
    PowerSeries.coeff (j+1) (plus q * minus q ^ (2*j+1)) = 0 := by
  let F := minus q ^ (2*j+1)
  have h : derivative ℝ (F * minus q) = -C (((2*j+1 : ℕ) : ℝ)+1) * (C q * F) := by
    rw [show F * minus q = minus q ^ (2*j+1+1) from (pow_succ _ _).symm,
      deriv_minus_pow, map_mul]
    unfold F
    ring
  have e := congrArg (PowerSeries.coeff j) h
  rw [PowerSeries.coeff_derivative, neg_mul, map_neg, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul] at e
  rw [show F * minus q = F - C q * (X * F) by unfold minus; ring,
    map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul] at e
  change PowerSeries.coeff (j+1) (plus q * F) = 0
  rw [show plus q * F = F + C q * (X * F) by unfold plus; ring,
    map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
  push_cast at e
  apply mul_left_cancel₀ (show (j : ℝ)+1 ≠ 0 by positivity)
  linear_combination e

theorem weight_zero (n r k : ℕ) : weight n r k 0 = 1 := by
  unfold weight
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [extractor, core, plus, minus, PowerSeries.constantCoeff_inv]

private theorem combine (q : ℝ) (m i : ℕ) :
    ((minus q)⁻¹)^m * minus q^(m+i) = minus q^i := by
  rw [pow_add, ← mul_assoc, ← mul_pow, minus_unit, one_pow, one_mul]

theorem extract_shift {n k i : ℕ} (r : ℕ) (hk : k ≤ n) (hi : i ≤ k) :
    extractor n r k * loopA n r * (((minus ((r:ℝ)-1))⁻¹)^2)^i =
      plus ((r:ℝ)-1) * ((minus ((r:ℝ)-1))⁻¹ * minus ((r:ℝ)-1)^(2*(k-i))) := by
  let q := (r:ℝ)-1
  let v := (r-2)*n
  have h : ((1+X : PS)⁻¹)^v * (1+X : PS)^v = 1 := by
    rw [← mul_pow, PowerSeries.inv_mul_cancel _ (by simp), one_pow]
  have hc : ((minus q)⁻¹)^(2*(n-k)+2*i) * minus q^(2*n) =
      minus q^(2*(k-i)) := by
    rw [show 2*n = 2*(n-k)+2*i+2*(k-i) by omega]
    exact combine q _ _
  change (plus q * (((minus q)⁻¹)^(2*(n-k)+1) * ((1+X : PS)⁻¹)^v)) *
    (minus q^(2*n) * (1+X : PS)^v) * (((minus q)⁻¹)^2)^i = _
  rw [← pow_mul, pow_succ ((minus q)⁻¹) (2*(n-k))]
  calc
    _ = plus q * ((minus q)⁻¹ * (((minus q)⁻¹)^(2*(n-k)+2*i) *
        minus q^(2*n))) * (((1+X : PS)⁻¹)^v * (1+X : PS)^v) := by
          rw [pow_add]
          ring
    _ = _ := by rw [h, hc, mul_one]

theorem extractor_column {n k : ℕ} (r i : ℕ) (hk : k ≤ n) :
    PowerSeries.coeff k (extractor n r k * loopA n r * loopT r ^ i) =
      if i = k then 1 else 0 := by
  let q := (r:ℝ)-1
  change PowerSeries.coeff k (extractor n r k * loopA n r *
    (X * ((minus q)⁻¹)^2)^i) = _
  rw [mul_pow, mul_left_comm, PowerSeries.coeff_X_pow_mul']
  by_cases hi : i ≤ k
  · rw [if_pos hi, extract_shift r hk hi]
    by_cases he : i = k
    · rw [if_pos he, he, Nat.sub_self, Nat.mul_zero, pow_zero, mul_one,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [plus, minus, PowerSeries.constantCoeff_inv]
    · rw [if_neg he]
      obtain ⟨j,hj⟩ : ∃ j, k-i = j+1 := ⟨k-i-1, by omega⟩
      rw [hj, show 2*(j+1) = 1+(2*j+1) by omega, pow_add, pow_one, ← mul_assoc _ (minus _),
        minus_unit, one_mul]
      exact central_zero _ _
  · rw [if_neg hi, if_neg (by omega : i ≠ k)]

/-- Exact for all pairings, including repeated edges. -/
theorem extract_count {n r k : ℕ} (hr : 3 ≤ r) (hk : k ≤ n) (p : Pairing n r) :
    (stubCount p k : ℝ) =
      ∑ j ∈ range (k+1), loopCoeff p j * weight n r k (k-j) := by
  have e : PowerSeries.coeff k (PowerSeries.mk (loopCoeff p) * extractor n r k) =
      (stubCount p k : ℝ) := by
    rw [loop_identity hr p, mul_comm, ← mul_assoc, mul_sum, map_sum]
    have col (i : ℕ) : PowerSeries.coeff k (extractor n r k * loopA n r *
        (C (stubCount p i : ℝ) * loopT r ^ i)) =
        (stubCount p i : ℝ) * (if i = k then 1 else 0) := by
      rw [mul_left_comm, PowerSeries.coeff_C_mul, extractor_column r i hk]
    simp only [col, mul_ite, mul_one, mul_zero]
    simp [hk]
  rw [← e, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk, weight]

end Virial.RandomMatching.Inverse
