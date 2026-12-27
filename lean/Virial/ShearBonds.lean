import Virial.Shear

/-!
# Generator displacements under the 15-degree shear

For one correct label the squared distance is a constant plus two terms
in the Gram matrix. The corresponding label of the other simplex attains
the minimum over wrong labels. If both labels are wrong, projection onto
the generator alone gives the stronger lower bound 9/2.
-/

noncomputable section
open scoped InnerProductSpace

namespace Virial.Crystal.Shear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} {q : Color n → E} {J : E ≃ₗᵢ[ℝ] E}

private theorem offset_sq : a ^ 2 = 1 / 2 := by
  unfold a
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem rotation_sq : (a + s) ^ 2 + s ^ 2 = 1 := by
  unfold a s
  linarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]

private theorem sine_nonneg : 0 ≤ s :=
  div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt (by norm_num))) (by norm_num)

private theorem across_inner (hq : Gram q) (k : Color n) :
    ⟪q k, q (flip k)⟫_ℝ = 0 ∧ ⟪q (flip k), q k⟫_ℝ = 0 := by
  have ht : k.1 ≠ (flip k).1 := by
    change k.1 ≠ !k.1
    cases k.1 <;> decide
  have h : k ≠ flip k := fun e => ht (congrArg Prod.fst e)
  constructor
  · rw [hq k (flip k), if_neg h, if_neg ht]
  · rw [hq (flip k) k, if_neg (Ne.symm h), if_neg (Ne.symm ht)]

private def segment (q : Color n → E) (k i j : Color n) : E :=
  p • q k + s • q (flip k) - a • q i - a • q j

private theorem one_correct (hq : Gram q) (k j : Color n) :
    ‖segment q k k j‖ ^ 2 =
      3 + 2 * a * s * (1 - ⟪q (flip k), q j⟫_ℝ) -
        2 * a * (2 * a + s) * ⟪q k, q j⟫_ℝ := by
  have e : segment q k k j =
      (2 * a + s) • q k + s • q (flip k) - a • q j := by
    unfold segment p
    module
  rw [e, norm_sub_sq_real, norm_add_sq_real]
  simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hq.unit, (across_inner hq k).1]
  linarith only [offset_sq, rotation_sq]

private theorem one_wrong (hn : 1 < n) (hq : Gram q) (k j : Color n) (hj : j ≠ k) :
    3 ≤ ‖segment q k k j‖ ^ 2 := by
  rw [one_correct hq]
  have hmax := real_inner_le_norm (q (flip k)) (q j)
  rw [hq.unit, hq.unit, one_mul] at hmax
  have ha : 0 ≤ a := by unfold a; positivity
  have hs := sine_nonneg
  have h₁ : 0 ≤ 2 * a * s := by positivity
  have h₂ : 0 ≤ 2 * a * (2 * a + s) := by positivity
  linarith only [mul_nonneg h₁ (sub_nonneg.mpr hmax),
    mul_nonpos_of_nonneg_of_nonpos h₂ (hq.off hn (Ne.symm hj))]

private theorem both_wrong (hn : 1 < n) (hq : Gram q) (k i j : Color n)
    (hi : i ≠ k) (hj : j ≠ k) : 3 ≤ ‖segment q k i j‖ ^ 2 := by
  have ha : 0 ≤ a := by unfold a; positivity
  have hu := real_inner_le_norm (q k) (segment q k i j)
  rw [hq.unit, one_mul] at hu
  have hl : 3 * a ≤ ⟪q k, segment q k i j⟫_ℝ := by
    simp only [segment, p, inner_sub_right, inner_add_right, real_inner_smul_right,
      (across_inner hq k).1, real_inner_self_eq_norm_sq, hq.unit]
    linarith only [sine_nonneg,
      mul_nonpos_of_nonneg_of_nonpos ha (hq.off hn (Ne.symm hi)),
      mul_nonpos_of_nonneg_of_nonpos ha (hq.off hn (Ne.symm hj))]
  have hs := pow_le_pow_left₀ (show 0 ≤ 3 * a by positivity) (hl.trans hu) 2
  linarith only [hs, offset_sq]

variable [NeZero n]

private theorem segment_sq (hJ : ∀ i, J (q i) = q (flip i))
    (x y : period q) (i j k : Color n)
    (he : raw q (y, true, j) - raw q (x, false, i) = q k) :
    dist (place q J (x, false, i)) (place q J (y, true, j)) ^ 2 =
      ‖segment q k i j‖ ^ 2 := by
  have hd := congrArg (stretch J) he
  rw [map_sub] at hd
  change stretch J (raw q (y, true, j)) - stretch J (raw q (x, false, i)) =
    p • q k + s • J (q k) at hd
  rw [hJ k] at hd
  have hv : place q J (y, true, j) - place q J (x, false, i) = segment q k i j := by
    simp only [place, if_true, Bool.false_eq_true, if_false, segment]
    rw [← hd]
    abel
  rw [dist_comm, dist_eq_norm, hv]

/-- A pair of correct labels realizes the unit external bond. -/
theorem generator_unit (hq : Gram q) (hJ : ∀ i, J (q i) = q (flip i))
    (x y : period q) (k : Color n)
    (he : raw q (y, true, k) - raw q (x, false, k) = q k) :
    dist (place q J (x, false, k)) (place q J (y, true, k)) ^ 2 = 1 := by
  rw [segment_sq hJ _ _ _ _ _ he, one_correct hq, (across_inner hq k).2,
    real_inner_self_eq_norm_sq, hq.unit]
  linarith only [offset_sq]

/-- The corresponding label of the other half gives squared distance three. -/
theorem generator_exact (hq : Gram q) (hJ : ∀ i, J (q i) = q (flip i))
    (x y : period q) (k : Color n)
    (he : raw q (y, true, flip k) - raw q (x, false, k) = q k) :
    dist (place q J (x, false, k)) (place q J (y, true, flip k)) ^ 2 = 3 := by
  rw [segment_sq hJ _ _ _ _ _ he, one_correct hq, (across_inner hq k).1,
    real_inner_self_eq_norm_sq, hq.unit]
  ring

/-- At a generator displacement all other label pairs are separated by at least √3. -/
theorem generator_sq (hn : n = 3 ∨ n = 4) (hq : Gram q)
    (hJ : ∀ i, J (q i) = q (flip i)) (x y : period q) (i j k : Color n)
    (he : raw q (y, true, j) - raw q (x, false, i) = q k) :
    (i = k ∧ j = k ∧ dist (place q J (x, false, i)) (place q J (y, true, j)) ^ 2 = 1) ∨
      3 ≤ dist (place q J (x, false, i)) (place q J (y, true, j)) ^ 2 := by
  have hn' : 1 < n := by omega
  by_cases hi : i = k
  · subst i
    by_cases hj : j = k
    · subst j
      exact Or.inl ⟨rfl, rfl, generator_unit hq hJ x y k he⟩
    · right
      rw [segment_sq hJ _ _ _ _ _ he]
      exact one_wrong hn' hq k j hj
  · right
    rw [segment_sq hJ _ _ _ _ _ he]
    by_cases hj : j = k
    · subst j
      rw [show segment q k i k = segment q k k i from sub_right_comm _ _ _]
      exact one_wrong hn' hq k i hi
    · exact both_wrong hn' hq k i j hi hj

end Virial.Crystal.Shear
