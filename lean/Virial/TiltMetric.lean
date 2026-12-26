import Virial.Tilt

/-!
# Metric and translation cell of the tilted lift

The horizontal and vertical factors are orthogonal even when the two
arguments come from different lattice triples. In the raw period group
all three Eisenstein coordinates are divisible by 1 − ω, while every
triple multiplied by three is a period. These facts give discreteness
and full rank after applying the two different scale factors.
-/

noncomputable section
open scoped InnerProductSpace

namespace Virial.Hex.Tilt

private theorem inner_sum_energy (z w : Triple) :
    ⟪embed z, embed w⟫_ℝ =
      ((energy (z + w) : ℝ) - (energy z : ℝ) - (energy w : ℝ)) / 4 := by
  have he := norm_embed (z + w)
  rw [map_add, norm_add_sq_real, norm_embed, norm_embed] at he
  linarith only [he]

/-- Physical normalization of the integer quadratic cost. -/
theorem cost_norm (a : ℝ) (z w : Triple) :
    cost a z w = 2 * ‖a • embed z + (1/129 : ℝ) • embed w‖ ^ 2 := by
  rw [cost, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, inner_sum_energy]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_embed]
  ring

private theorem split_embed (z : Triple) : embed z = embed (H z) + embed (V z) := by
  rw [← map_add]
  have h : H z + V z = z := by ext <;> simp [H, V]
  rw [h]

private theorem orth (z w : Triple) : ⟪embed (H z), embed (V w)⟫_ℝ = 0 := by
  have he : energy (H z + V w) = energy (H z) + energy (V w) := by
    simp [energy, H, V, Hex.sq]
  rw [inner_sum_energy, he, Int.cast_add]
  ring

private theorem split_cost (z w : Triple) :
    2 * ‖scale z + (1/129 : ℝ) • embed w‖ ^ 2 =
      cost P (H z) (H w) + cost Y (V z) (V w) := by
  have he : scale z + (1/129 : ℝ) • embed w =
      (P • embed (H z) + (1/129 : ℝ) • embed (H w)) +
      (Y • embed (V z) + (1/129 : ℝ) • embed (V w)) := by
    rw [split_embed w, smul_add]
    change (P • embed (H z) + Y • embed (V z)) + _ = _
    abel
  rw [he, norm_add_sq_real, cost_norm, cost_norm]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    orth, mul_zero, add_zero]
  ring

/-- Exact distance test in the two horizontal planes and the vertical plane. -/
theorem metric (x y : Index) (b c : Bool) (i j : Label) :
    2 * dist (place (x, b, i)) (place (y, c, j)) ^ 2 =
      cost P (H (center y c - center x b)) (H (body c y.1 j - body b x.1 i)) +
      cost Y (V (center y c - center x b)) (V (body c y.1 j - body b x.1 i)) := by
  have he : place (y, c, j) - place (x, b, i) =
      scale (center y c - center x b) + (1/129 : ℝ) • embed (body c y.1 j - body b x.1 i) := by
    simp only [place, map_sub, smul_sub]
    abel
  rw [dist_comm, dist_eq_norm, he, split_cost]

private theorem lattice_three (z : Triple) :
    lattice (unLattice ((3 : ℕ) • z)) = (3 : ℕ) • z := by
  ext <;> simp [lattice, piMul, unLattice, unPi, third] <;> omega

private theorem scale_mem (z : Triple) :
    scale z ∈ Submodule.span ℝ (Set.range shifts) := by
  have h : IsUnit (3 : ℝ) := isUnit_iff_ne_zero.mpr (by norm_num)
  apply ((Submodule.span ℝ (Set.range shifts)).smul_mem_iff_of_isUnit h).mp
  rw [ofNat_smul_eq_nsmul, ← map_nsmul, ← lattice_three]
  exact Submodule.subset_span ⟨unLattice ((3 : ℕ) • z), rfl⟩

private theorem span_shifts : Submodule.span ℝ (Set.range shifts) = ⊤ := by
  let S := Submodule.span ℝ (Set.range shifts)
  apply top_unique
  rw [← span_embed]
  apply Submodule.span_le.mpr
  rintro _ ⟨z, rfl⟩
  rw [split_embed z]
  apply S.add_mem
  · have hp : IsUnit P := isUnit_iff_ne_zero.mpr (by linarith only [P_bound])
    apply (S.smul_mem_iff_of_isUnit hp).mp
    have he : scale (H z) = P • embed (H z) := by
      change P • embed (H z) + Y • embed 0 = _
      rw [map_zero, smul_zero, add_zero]
    rw [← he]
    exact scale_mem _
  · have hy : IsUnit Y := isUnit_iff_ne_zero.mpr (by linarith only [Y_bound])
    apply (S.smul_mem_iff_of_isUnit hy).mp
    have he : scale (V z) = Y • embed (V z) := by
      change P • embed 0 + Y • embed (V z) = _
      rw [map_zero, smul_zero, zero_add]
    rw [← he]
    exact scale_mem _

private theorem scale_lower (z : Triple) : 1 / 2 * ‖embed z‖ ^ 2 ≤ ‖scale z‖ ^ 2 := by
  have hp : 1 / 2 ≤ P ^ 2 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16 / 5) P_bound.le 2]
  have hy : 1 / 2 ≤ Y ^ 2 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 10) Y_bound.le 2]
  change _ ≤ ‖P • embed (H z) + Y • embed (V z)‖ ^ 2
  rw [split_embed z, norm_add_sq_real, norm_add_sq_real]
  simp only [real_inner_smul_left, real_inner_smul_right, orth, mul_zero, add_zero,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hp (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hy (sq_nonneg _))

private theorem pi_energy (p : Plane) : sq (piMul p) = 3 * sq p := by
  simp [piMul, Hex.sq]
  ring

private theorem lattice_energy (z : Triple) : ∃ m : ℤ, energy (lattice z) = 3 * m := by
  let w : Plane := z.1 - z.2.1 + (2*z.2.2.1 - z.2.2.2, z.2.2.1 + z.2.2.2)
  have hw : piMul w = piMul z.1 - piMul z.2.1 + 3 • z.2.2 := by
    ext <;> simp [w, piMul] <;> ring
  refine ⟨sq z.1 + sq z.2.1 + sq w, ?_⟩
  change sq (piMul z.1) + sq (piMul z.2.1) +
    sq (piMul z.1 - piMul z.2.1 + 3 • z.2.2) = _
  rw [← hw, pi_energy, pi_energy, pi_energy]
  ring

private theorem shifts_discrete (z : Triple) (hz : z ≠ 0) : 1 / 2 ≤ ‖shifts z‖ ^ 2 := by
  have hne : embed (lattice z) ≠ 0 := by
    intro he
    have hl := injective_embed (he.trans (map_zero embed).symm)
    apply hz
    apply shift_injective
    change stretch (lattice z) = shift 0
    rw [hl, map_zero, map_zero]
  have he : 0 < energy (lattice z) := by
    have hp := pow_pos (norm_pos_iff.mpr hne) 2
    rw [norm_embed] at hp
    exact_mod_cast (show (0 : ℝ) < energy (lattice z) by linarith only [hp])
  obtain ⟨m, hm⟩ := lattice_energy z
  have hi : 3 ≤ energy (lattice z) := by omega
  have hr : (3 : ℝ) ≤ energy (lattice z) := by exact_mod_cast hi
  have hs := scale_lower (lattice z)
  rw [norm_embed] at hs
  change 1 / 2 ≤ ‖scale (lattice z)‖ ^ 2
  linarith only [hr, hs]

private def representatives : Triple × (Phase × Bool × Label) ≃ Site where
  toFun u := ((u.2.1, u.1), u.2.2)
  invFun u := (u.1.2, u.1.1, u.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Three phases, two sides and six labels give 36 sites per translation cell. -/
theorem cell : Virial.Cell place shifts 36 := by
  refine Cell.make (p := place) (L := shifts) representatives ?_ ?_ span_shifts shifts_discrete
  · simp [Label, Crystal.Color, Phase]
  · rintro t ⟨k,b,i⟩
    change scale (lattice t + rep b k) + (1/129 : ℝ) • embed (body b k i) =
      scale (lattice t) + (scale (lattice 0 + rep b k) + (1/129 : ℝ) • embed (body b k i))
    rw [map_zero, zero_add, map_add, add_assoc]

end Virial.Hex.Tilt
