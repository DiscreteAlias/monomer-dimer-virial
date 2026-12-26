import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Separation bounds for a unit bipartite block

The local argument in `audit/Dimensions.tex`, page 2, works in any real inner
product space. Both sums over a part count ordered pairs, including the
zero diagonal. No periodicity or ambient dimension hypothesis is needed.
-/

noncomputable section
open scoped InnerProductSpace

namespace Virial.BlockGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} {x y : Fin n → E}

/-- Every pair across the two parts is a unit bond. -/
def UnitBlock (x y : Fin n → E) : Prop :=
  ∀ i j, ‖x i - y j‖ = 1

/-- Lower bound on squared distances within one part, off the diagonal. -/
def SqGap (x : Fin n → E) (d : ℝ) : Prop :=
  ∀ i j, i ≠ j → d ≤ ‖x i - x j‖ ^ 2

/-- The optimal squared global gap for a block with two parts of size n. -/
def optSq (n : ℕ) : ℝ := (n : ℝ) / ((n : ℝ) - 1)

/-- Total squared distance, using ordered pairs. -/
def energy (x y : Fin n → E) : ℝ :=
  ∑ i, ∑ j, ‖x i - y j‖ ^ 2

theorem row_energy (a : E) (y : Fin n → E) :
    (∑ j, ‖a - y j‖ ^ 2) =
      (n : ℝ) * ‖a‖ ^ 2 - 2 * ⟪a, ∑ j, y j⟫_ℝ + ∑ j, ‖y j‖ ^ 2 := by
  simp only [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, ← inner_sum]

theorem energy_eq (x y : Fin n → E) :
    energy x y =
      (n : ℝ) * ((∑ i, ‖x i‖ ^ 2) + ∑ j, ‖y j‖ ^ 2) -
        2 * ⟪∑ i, x i, ∑ j, y j⟫_ℝ := by
  unfold energy
  simp only [row_energy, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, ← sum_inner]
  ring

/-- The centroid discrepancy accounts for precisely the missing energy. -/
theorem block_identity (hxy : UnitBlock x y) :
    energy x x + energy y y + 2 * ‖(∑ i, x i) - ∑ j, y j‖ ^ 2 =
      2 * (n : ℝ) ^ 2 := by
  have h : energy x y = (n : ℝ) ^ 2 := by
    unfold UnitBlock at hxy
    simp [energy, hxy, sq, nsmul_eq_mul]
  rw [energy_eq] at h
  rw [energy_eq, energy_eq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      norm_sub_sq_real]
  linarith only [h]

private def base (d : ℝ) (i j : Fin n) : ℝ := d - if j = i then d else 0

private theorem base_sum (d : ℝ) (i : Fin n) :
    (∑ j, base d i j) = ((n : ℝ) - 1) * d := by
  simp [base, Finset.sum_sub_distrib, nsmul_eq_mul, sub_mul]

omit [InnerProductSpace ℝ E] in
private theorem base_le {d : ℝ} (hx : SqGap x d) (i j : Fin n) :
    base d i j ≤ ‖x i - x j‖ ^ 2 := by
  by_cases h : j = i
  · simp [base, h]
  · simpa [base, h] using hx i j (Ne.symm h)

omit [InnerProductSpace ℝ E] in
private theorem row_lower {d : ℝ} (hx : SqGap x d) (i : Fin n) :
    ((n : ℝ) - 1) * d ≤ ∑ j, ‖x i - x j‖ ^ 2 := by
  rw [← base_sum d i]
  exact Finset.sum_le_sum fun j _ => base_le hx i j

omit [InnerProductSpace ℝ E] in
theorem energy_lower {d : ℝ} (hx : SqGap x d) :
    (n : ℝ) * (((n : ℝ) - 1) * d) ≤ energy x x := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => row_lower hx i
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    energy] using h

/-- A global nonedge lower bound cannot exceed the within-block obstruction. -/
theorem global_bound_sq (hn : 1 < n) (hxy : UnitBlock x y) {d : ℝ}
    (hx : SqGap x d) (hy : SqGap y d) : d ≤ optSq n := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  apply (le_div_iff₀ (sub_pos.mpr hn')).2
  refine le_of_mul_le_mul_left ?_ (show 0 < (n : ℝ) by linarith)
  linarith only [energy_lower hx, energy_lower hy, block_identity hxy,
    sq_nonneg ‖(∑ i, x i) - ∑ j, y j‖]

theorem global_bound (hn : 1 < n) (hxy : UnitBlock x y) {g : ℝ} (hg : 0 ≤ g)
    (hx : ∀ i j, i ≠ j → g ≤ ‖x i - x j‖)
    (hy : ∀ i j, i ≠ j → g ≤ ‖y i - y j‖) :
    g ≤ Real.sqrt (optSq n) :=
  Real.le_sqrt_of_sq_le (global_bound_sq hn hxy
    (fun i j hij => pow_le_pow_left₀ hg (hx i j hij) 2)
    (fun i j hij => pow_le_pow_left₀ hg (hy i j hij) 2))

/-- The two directions are orthogonal even before imposing equality. -/
theorem differences_orthogonal (hxy : UnitBlock x y) (i j a b : Fin n) :
    ⟪x i - x j, y a - y b⟫_ℝ = 0 := by
  have h (s t : Fin n) : ‖x s‖ ^ 2 - 2 * ⟪x s, y t⟫_ℝ + ‖y t‖ ^ 2 = 1 := by
    rw [← norm_sub_sq_real, hxy s t, one_pow]
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  linarith only [h i a, h i b, h j a, h j b]

/-- Data forced on either part at the optimal gap. -/
structure OptimalHalf (x : Fin n → E) (o : E) : Prop where
  sum_eq : (∑ i, x i) = (n : ℝ) • o
  radius : ∀ i, ‖x i - o‖ ^ 2 = 1 / 2
  equidistant : ∀ i j, i ≠ j → ‖x i - x j‖ ^ 2 = optSq n

private theorem opt_mul (hn : 1 < n) :
    ((n : ℝ) - 1) * optSq n = (n : ℝ) := by
  have h : 1 < (n : ℝ) := by exact_mod_cast hn
  rw [optSq, mul_comm]
  exact div_mul_cancel₀ _ (sub_pos.mpr h).ne'

private theorem optimal_half (hn : 1 < n) (hx : SqGap x (optSq n))
    (ht : energy x x = (n : ℝ) ^ 2) {o : E} (ho : (∑ i, x i) = (n : ℝ) • o) :
    OptimalHalf x o := by
  have hrow (i : Fin n) : (n : ℝ) = ∑ j, ‖x i - x j‖ ^ 2 := by
    have hl (k : Fin n) (_ : k ∈ Finset.univ) :
        (n : ℝ) ≤ ∑ j, ‖x k - x j‖ ^ 2 := by
      simpa only [opt_mul hn] using row_lower hx k
    refine (Finset.sum_eq_sum_iff_of_le hl).mp ?_ i (Finset.mem_univ i)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, energy, sq] using ht.symm
  refine ⟨ho, ?_, ?_⟩
  · intro i
    have hr := hrow i
    rw [row_energy, ho, real_inner_smul_right] at hr
    rw [energy_eq, real_inner_self_eq_norm_sq, ho, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)] at ht
    have hm := congrArg (fun t : ℝ => (n : ℝ) * t) hr
    have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    rw [norm_sub_sq_real]
    apply mul_left_cancel₀ (pow_ne_zero 2 hn0)
    linarith only [ht, hm]
  · intro i j hij
    have hl (k : Fin n) (_ : k ∈ Finset.univ) :
        base (optSq n) i k ≤ ‖x i - x k‖ ^ 2 := base_le hx i k
    have he : (∑ k, base (optSq n) i k) = ∑ k, ‖x i - x k‖ ^ 2 := by
      rw [base_sum, opt_mul hn, hrow i]
    have heq := (Finset.sum_eq_sum_iff_of_le hl).mp he j (Finset.mem_univ j)
    simpa [base, Ne.symm hij] using heq.symm

/-- Equality forces a common centroid, two half-unit squared radii, and
equal off-diagonal distances in each part. -/
theorem optimal_block (hn : 1 < n) (hxy : UnitBlock x y)
    (hx : SqGap x (optSq n)) (hy : SqGap y (optSq n)) :
    ∃ o : E, OptimalHalf x o ∧ OptimalHalf y o := by
  have hl := energy_lower hx
  have hr := energy_lower hy
  rw [opt_mul hn] at hl hr
  have hi := block_identity hxy
  have hs := sq_nonneg ‖(∑ i, x i) - ∑ j, y j‖
  have hx' : energy x x = (n : ℝ) ^ 2 := by linarith only [hl, hr, hi, hs]
  have hy' : energy y y = (n : ℝ) ^ 2 := by linarith only [hl, hr, hi, hs]
  have hzero : ‖(∑ i, x i) - ∑ j, y j‖ ^ 2 = 0 := by
    linarith only [hx', hy', hi]
  have hsum : (∑ i, x i) = ∑ j, y j :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  let o := (n : ℝ)⁻¹ • ∑ i, x i
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have ho : (∑ i, x i) = (n : ℝ) • o := by
    exact (smul_inv_smul₀ (show (n : ℝ) ≠ 0 by linarith) _).symm
  exact ⟨o, optimal_half hn hx hx' ho, optimal_half hn hy hy' (hsum.symm.trans ho)⟩

/-- Exact average identity, multiplied by n to keep it valid for n = 0. -/
theorem external_sum {a p o : E} (hp : ‖p - a‖ = 1)
    (hy : ∀ j, ‖a - y j‖ = 1) (ho : (∑ j, y j) = (n : ℝ) • o) :
    (∑ j, ‖p - y j‖ ^ 2) = (n : ℝ) * (2 + 2 * ⟪p - a, a - o⟫_ℝ) := by
  have h (j : Fin n) :
      ‖p - y j‖ ^ 2 = 2 + 2 * (⟪p - a, a⟫_ℝ - ⟪p - a, y j⟫_ℝ) := by
    rw [← sub_add_sub_cancel p a (y j), norm_add_sq_real, hp, hy j, inner_sub_right]
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← inner_sum, ho, real_inner_smul_right, inner_sub_right]
  ring

/-- At least one neighbor in the opposite part lies within the interblock
bound of the external match. Only the matching port's radius is needed. -/
theorem interblock_bound (hn : 0 < n) {a p o : E} (hp : ‖p - a‖ = 1)
    (hy : ∀ j, ‖a - y j‖ = 1) (ho : (∑ j, y j) = (n : ℝ) • o)
    (ha : ‖a - o‖ ^ 2 = 1 / 2) :
    ∃ j, ‖p - y j‖ ≤ Real.sqrt (2 + Real.sqrt 2) := by
  have hc := real_inner_le_norm (p - a) (a - o)
  rw [hp, one_mul] at hc
  have hr : 2 * ‖a - o‖ ≤ Real.sqrt 2 := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, ha]
    norm_num
  have hs : (∑ j, ‖p - y j‖ ^ 2) ≤ ∑ _j : Fin n, (2 + Real.sqrt 2) := by
    rw [external_sum hp hy ho, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (by linarith only [hc, hr]) (Nat.cast_nonneg n)
  have hu : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le hu hs
  exact ⟨j, Real.le_sqrt_of_sq_le hj⟩

/-- The interblock conclusion with the centroid and radius derived from
the optimal global gap. Interchanging the two parts covers the other end. -/
theorem optimal_interblock_bound (hn : 1 < n) (hxy : UnitBlock x y)
    (hx : SqGap x (optSq n)) (hy : SqGap y (optSq n))
    (i : Fin n) {p : E} (hp : ‖p - x i‖ = 1) :
    ∃ j, ‖p - y j‖ ≤ Real.sqrt (2 + Real.sqrt 2) := by
  obtain ⟨o, hxo, hyo⟩ := optimal_block hn hxy hx hy
  exact interblock_bound (lt_trans Nat.zero_lt_one hn) hp (hxy i)
    hyo.sum_eq (hxo.radius i)

end Virial.BlockGeometry
