import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The infinite tail in audit page 9 and checks/error.py.
The finite index type may be just the endpoints reached by a fixed half-walk.
The middle walks are permitted to leave this set. -/
namespace Virial.ReturnTail

variable {ι : Type*} [Fintype ι]

/-- Only a row sum upper bound is needed after restricting to the finite support. -/
theorem kernel_bound (u : ι → ℝ) (K : ι → ι → ℝ) {B : ℝ}
    (hn : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (hr : ∀ i, ∑ j, K i j ≤ B) :
    (∑ i, ∑ j, K i j * u i * u j) ≤ B * ∑ i, (u i)^2 := by
  have hrow : (∑ i, ∑ j, K i j * (u i)^2) ≤ B * ∑ i, (u i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)
  have hcol : (∑ i, ∑ j, K i j * (u j)^2) ≤ B * ∑ i, (u i)^2 := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, ∑ i, K j i * (u j)^2 := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        rw [hs i j]
      _ ≤ _ := hrow
  have hp : 2 * (∑ i, ∑ j, K i j * u i * u j) ≤
      (∑ i, ∑ j, K i j * (u i)^2) + (∑ i, ∑ j, K i j * (u j)^2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    nlinarith [mul_nonneg (hn i j) (sq_nonneg (u i - u j))]
  linarith

/-- Let j index walks of length 2h + 2 + 2j. The inputs are the inequality
obtained by dropping both join constraints and the row count for the middle.
Here t is the initial power b^(2h-1). We derive convergence and a closed bound. -/
theorem return_tail (u : ι → ℝ) (K : ℕ → ι → ι → ℝ) (count : ℕ → ℝ)
    {k b t : ℝ} (hk : 1 < k) (hb : 0 ≤ b) (ht : 0 ≤ t) (hsub : (k-1)*b < 1)
    (hn : ∀ j i l, 0 ≤ K j i l) (hs : ∀ j i l, K j i l = K j l i)
    (hr : ∀ j i, ∑ l, K j i l ≤ k * (k-1)^(2*j+1))
    (hc : ∀ j, 0 ≤ count j)
    (hjoin : ∀ j, k * count j ≤ ∑ i, ∑ l, K j i l * u i * u l) :
    Summable (fun j : ℕ => count j * t * b^(2*j+2)) ∧
    (∑' j : ℕ, count j * t * b^(2*j+2)) ≤
      (∑ i, (u i)^2) * t * (k-1) * b^2 / (1 - ((k-1)*b)^2) := by
  let C := ∑ i, (u i)^2
  have hk' : 0 < k := by linarith
  have hm : 0 ≤ (k-1)*b := mul_nonneg (by linarith) hb
  have hsq : ((k-1)*b)^2 < 1 := by nlinarith
  have hseries := (hasSum_geometric_of_lt_one (sq_nonneg _) hsq).mul_left
    (C * t * (k-1) * b^2)
  have hpoint (j : ℕ) : count j * t * b^(2*j+2) ≤
      C * t * (k-1) * b^2 * (((k-1)*b)^2)^j := by
    have hu := (hjoin j).trans (kernel_bound u (K j) (hn j) (hs j) (hr j))
    have hcount : count j ≤ (k-1)^(2*j+1) * C := by
      apply (mul_le_mul_iff_right₀ hk').mp
      simpa only [mul_assoc] using hu
    calc
      _ ≤ ((k-1)^(2*j+1) * C) * t * b^(2*j+2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcount ht) (pow_nonneg hb _)
      _ = _ := by
        rw [← pow_mul, mul_pow, pow_add (k-1) (2*j), pow_add b (2*j)]
        ring
  have hsum : Summable (fun j : ℕ => count j * t * b^(2*j+2)) :=
    Summable.of_nonneg_of_le
      (fun j => mul_nonneg (mul_nonneg (hc j) ht) (pow_nonneg hb _)) hpoint hseries.summable
  refine ⟨hsum, ?_⟩
  rw [div_eq_mul_inv]
  exact hasSum_le hpoint hsum.hasSum hseries

end Virial.ReturnTail
