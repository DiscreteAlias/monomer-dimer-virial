import Virial.BlockGeometry

/-!
# Rigidity of an extremal external bond

Equality in the interblock bound forces the unit bond to point outwards
along the radius. Conversely, this radial direction realizes the bound
against every port of the opposite part of an optimal block. The converse
is local and makes no assertion about additional blocks in a packing.
-/

noncomputable section
open scoped InnerProductSpace

namespace Virial.BlockGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} {x y : Fin n → E} {a p o : E}

/-- Attainment forces outward radial alignment. Only the centroid of the
neighbors and the radius of the matched port are required. -/
theorem radial_of_interblock (hn : 0 < n) (hp : ‖p - a‖ = 1)
    (hy : ∀ j, ‖a - y j‖ = 1) (ho : (∑ j, y j) = (n : ℝ) • o)
    (ha : ‖a - o‖ ^ 2 = 1 / 2) (hl : ∀ j, 2 + Real.sqrt 2 ≤ ‖p - y j‖ ^ 2) :
    p - a = Real.sqrt 2 • (a - o) := by
  have hs : (n : ℝ) * (2 + Real.sqrt 2) ≤
      (n : ℝ) * (2 + 2 * ⟪p - a, a - o⟫_ℝ) := by
    rw [← external_sum hp hy ho]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using (Finset.sum_le_sum (s := Finset.univ) fun j _ => hl j)
  have hi : Real.sqrt 2 ≤ 2 * ⟪p - a, a - o⟫_ℝ := by
    have h := le_of_mul_le_mul_left hs (Nat.cast_pos.mpr hn)
    linarith only [h]
  have hm := mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg 2)
  have htwo := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  refine le_antisymm ?_ (sq_nonneg _)
  rw [norm_sub_sq_real, hp, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, htwo, ha]
  linarith only [hm, htwo]

/-- Conversely, when the neighbors have the same radius, the radial unit
bond realizes the upper bound simultaneously against every neighbor. -/
theorem radial_distances (hp : p - a = Real.sqrt 2 • (a - o))
    (ha : ‖a - o‖ ^ 2 = 1 / 2) (hy : ∀ j, ‖a - y j‖ = 1)
    (hr : ∀ j, ‖y j - o‖ ^ 2 = 1 / 2) :
    ‖p - a‖ = 1 ∧ ∀ j, ‖p - y j‖ = Real.sqrt (2 + Real.sqrt 2) := by
  have hb : ‖p - a‖ ^ 2 = 1 := by
    rw [hp, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), ha]
    norm_num
  constructor
  · rw [← Real.sqrt_sq (norm_nonneg (p - a)), hb, Real.sqrt_one]
  · intro j
    have h : ‖(a - o) - (a - y j)‖ ^ 2 = 1 / 2 := by
      rw [sub_sub_sub_cancel_left, hr j]
    rw [norm_sub_sq_real, ha, hy j] at h
    have hi : ⟪a - o, a - y j⟫_ℝ = 1 / 2 := by linarith only [h]
    rw [← Real.sqrt_sq (norm_nonneg (p - y j)), ← sub_add_sub_cancel p a (y j),
      norm_add_sq_real, hb, hp, real_inner_smul_left, hi, hy j]
    congr 1
    ring

/-- For every port of an optimal block the lower bound on all external
nonedges to the opposite part holds precisely for the radial unit bond. -/
theorem optimal_interblock_rigidity (hn : 1 < n) (hxy : UnitBlock x y)
    (hx : SqGap x (optSq n)) (hy : SqGap y (optSq n)) :
    ∃ o : E, OptimalHalf x o ∧ OptimalHalf y o ∧ ∀ (i : Fin n) (p : E),
      (‖p - x i‖ = 1 ∧ ∀ j, Real.sqrt (2 + Real.sqrt 2) ≤ ‖p - y j‖) ↔
        p - x i = Real.sqrt 2 • (x i - o) := by
  obtain ⟨o, hxo, hyo⟩ := optimal_block hn hxy hx hy
  refine ⟨o, hxo, hyo, ?_⟩
  intro i p
  constructor
  · rintro ⟨hp, hl⟩
    refine radial_of_interblock (lt_trans Nat.zero_lt_one hn) hp (hxy i)
      hyo.sum_eq (hxo.radius i) ?_
    intro j
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hl j) 2
    have hs : 0 ≤ 2 + Real.sqrt 2 := add_nonneg (by norm_num) (Real.sqrt_nonneg 2)
    rw [Real.sq_sqrt hs] at h
    exact h
  · intro hp
    obtain ⟨hb, he⟩ := radial_distances hp (hxo.radius i) (hxy i) hyo.radius
    exact ⟨hb, fun j => (he j).ge⟩

/-- Local attainment by one external point, without a hypothesis on its
position. This does not construct a periodic placement. -/
theorem radial_witness (hn : 1 < n) (hxy : UnitBlock x y)
    (hx : SqGap x (optSq n)) (hy : SqGap y (optSq n)) (i : Fin n) :
    ∃ p : E, ‖p - x i‖ = 1 ∧ ∀ j, ‖p - y j‖ = Real.sqrt (2 + Real.sqrt 2) := by
  obtain ⟨o, hxo, hyo⟩ := optimal_block hn hxy hx hy
  refine ⟨x i + Real.sqrt 2 • (x i - o), ?_⟩
  exact radial_distances (add_sub_cancel_left _ _) (hxo.radius i) (hxy i) hyo.radius

end Virial.BlockGeometry
