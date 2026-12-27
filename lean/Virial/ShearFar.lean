import Virial.Shear
import Virial.PeriodGap

/-!
# Distant pairs after shearing the two-simplex lattice

We bound the center separation and the offset cost separately. A common
lower bound of 7/4 on site distances suffices. For the exceptional opposite
coset vectors in dimension four, the Gram entries give a better estimate
than the least stretch alone.
-/

noncomputable section
open scoped InnerProductSpace

namespace Virial.Crystal.Shear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} {q : Color n → E} {J : E ≃ₗᵢ[ℝ] E}

private theorem radius_sq : a ^ 2 = 1 / 2 := by
  rw [a, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem radius_nonneg : 0 ≤ a := by unfold a; positivity

private theorem radius_bound : a + a ≤ 17 / 12 := by
  nlinarith only [radius_sq]

private theorem shear_lower : 1 / 4 ≤ s := by
  have h₆ : 29 / 12 ≤ Real.sqrt 6 := Real.le_sqrt_of_sq_le (by norm_num)
  have h₂ : Real.sqrt 2 ≤ 17 / 12 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  unfold s
  linarith only [h₆, h₂]

private theorem cross_lower : (19 / 6 : ℝ) ^ 2 ≤ 2 * (p ^ 2 + s ^ 2 - p * s) := by
  have ha : 7 / 10 ≤ a := by nlinarith only [radius_nonneg, radius_sq]
  have hp := mul_le_mul ha shear_lower (by norm_num) radius_nonneg
  unfold p
  linarith only [radius_sq, hp, sq_nonneg s]

private theorem enlarged (J : E ≃ₗᵢ[ℝ] E) (d : E) :
    9 / 2 * ‖d‖ ^ 2 ≤ ‖stretch J d‖ ^ 2 := by
  have h := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num) radius_nonneg)
    (norm_nonneg d)) (expansion J d) 2
  rw [mul_pow, mul_pow, radius_sq] at h
  linarith only [h]

private theorem gram_lower (hn : n = 3 ∨ n = 4) (hq : Gram q) (i j : Color n) :
    -1 / 2 ≤ ⟪q i, q j⟫_ℝ := by
  rw [hq i j]
  split
  · norm_num
  split
  · rcases hn with rfl | rfl <;> norm_num
  · norm_num

private theorem exceptional (hn : n = 3 ∨ n = 4) (hq : Gram q)
    (hJ : ∀ i, J (q i) = q (flip i)) {d : E} {i j : Fin n}
    (hd : d = -q (false, i) + -q (true, j)) :
    (19 / 6 : ℝ) ^ 2 ≤ ‖stretch J d‖ ^ 2 := by
  have hd₂ : ‖d‖ ^ 2 = 2 := by
    rw [hd, norm_add_sq_real, norm_neg, norm_neg, hq.unit, hq.unit, inner_neg_neg,
      hq (false, i) (true, j)]
    norm_num
  have h₁ : ⟪q (false, i), q (flip (false, i))⟫_ℝ = 0 := by
    rw [hq _ _]
    simp [flip]
  have h₂ : ⟪q (true, j), q (flip (true, j))⟫_ℝ = 0 := by
    rw [hq _ _]
    simp [flip]
  have hinner : -1 ≤ ⟪d, J d⟫_ℝ := by
    rw [hd, map_add, map_neg, map_neg, hJ, hJ]
    simp only [inner_add_left, inner_add_right, inner_neg_neg, h₁, h₂]
    linarith only [gram_lower hn hq (false, i) (flip (true, j)),
      gram_lower hn hq (true, j) (flip (false, i))]
  have hs : 0 ≤ s := by linarith only [shear_lower]
  have hp : 0 ≤ p := add_nonneg (mul_nonneg (by norm_num) radius_nonneg) hs
  have hps := mul_le_mul_of_nonneg_left hinner (mul_nonneg hp hs)
  change (19 / 6 : ℝ) ^ 2 ≤ ‖p • d + s • J d‖ ^ 2
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
    LinearIsometryEquiv.norm_map, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs, hd₂]
  linarith only [cross_lower, hps]

private def off (q : Color n → E) (u : Site q) : E :=
  if u.2.1 then -(a • q u.2.2) else a • q u.2.2

private theorem off_norm (hq : Gram q) (u : Site q) : ‖off q u‖ = a := by
  unfold off
  split <;> simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg radius_nonneg, hq.unit]

variable [NeZero n]

private theorem separated {u v : Site q}
    (h : 7 / 4 + ‖off q v - off q u‖ ≤ ‖stretch J (raw q v - raw q u)‖) :
    3 ≤ dist (place q J u) (place q J v) ^ 2 := by
  have he : place q J v - place q J u - (off q v - off q u) =
      stretch J (raw q v - raw q u) := by
    rw [map_sub]
    unfold place off
    abel
  have ht := norm_sub_le (place q J v - place q J u) (off q v - off q u)
  rw [he, ← dist_eq_norm, dist_comm] at ht
  have hd : 7 / 4 ≤ dist (place q J u) (place q J v) := by linarith only [h, ht]
  nlinarith only [hd]

/-- Period differences cost at least three in center distance. On like
sides the offset difference is at most the diameter of one block. -/
theorem far_like (hn : n = 3 ∨ n = 4) (hq : Gram q) (J : E ≃ₗᵢ[ℝ] E)
    (x y : period q) (b : Bool) (i j : Color n) (hxy : x ≠ y) :
    3 ≤ dist (place q J (x,b,i)) (place q J (y,b,j)) ^ 2 := by
  let d := raw q (y,b,j) - raw q (x,b,i)
  have hg : 2 ≤ ‖d‖ ^ 2 := by
    simp only [d, raw, add_sub_add_right_eq_sub]
    apply period_gap hn hq ((period q).sub_mem y.property x.property)
    exact fun h => hxy (Subtype.ext (sub_eq_zero.mp h).symm)
  have hc : 3 ≤ ‖stretch J d‖ := by
    nlinarith only [enlarged J d, hg, norm_nonneg (stretch J d)]
  have ho : ‖off q (y,b,j) - off q (x,b,i)‖ ^ 2 = 1 - ⟪q j, q i⟫_ℝ := by
    have h := Virial.Crystal.inside_sq hq x b j i
    rw [dist_eq_norm] at h
    simp only [Virial.Crystal.place, raw, add_sub_add_left_eq_sub] at h
    exact h
  have hu : ‖off q (y,b,j) - off q (x,b,i)‖ ≤ 5 / 4 := by
    nlinarith only [ho, gram_lower hn hq j i]
  apply separated
  change 7 / 4 + ‖off q (y,b,j) - off q (x,b,i)‖ ≤ ‖stretch J d‖
  linarith only [hu, hc]

/-- Opposite centers outside the generator pairs remain separated,
including the two-negative-vertex case for triangles. -/
theorem far_unlike (hn : n = 3 ∨ n = 4) (hq : Gram q)
    (hJ : ∀ i, J (q i) = q (flip i)) (x y : period q) (i j : Color n)
    (h : ¬ ∃ k, raw q (y,true,j) - raw q (x,false,i) = q k) :
    3 ≤ dist (place q J (x,false,i)) (place q J (y,true,j)) ^ 2 := by
  let d := raw q (y,true,j) - raw q (x,false,i)
  have hm : d - q (base n) ∈ period q := by
    have he : d - q (base n) = (y : E) - x := by
      change (y : E) + q (base n) - ((x : E) + 0) - q (base n) = (y : E) - x
      abel
    rw [he]
    exact (period q).sub_mem y.property x.property
  have hc₂ : (19 / 6 : ℝ) ^ 2 ≤ ‖stretch J d‖ ^ 2 := by
    rcases coset_gap_strong hn hq hm with hgen | ⟨_, _, _, hd⟩ | hg
    · exact (h hgen).elim
    · exact exceptional hn hq hJ hd
    · linarith only [enlarged J d, hg]
  have hc : 19 / 6 ≤ ‖stretch J d‖ := by
    nlinarith only [hc₂, norm_nonneg (stretch J d)]
  have hu : ‖off q (y,true,j) - off q (x,false,i)‖ ≤ 17 / 12 := by
    refine (norm_sub_le _ _).trans ?_
    rw [off_norm hq, off_norm hq]
    exact radius_bound
  apply separated
  change 7 / 4 + ‖off q (y,true,j) - off q (x,false,i)‖ ≤ ‖stretch J d‖
  linarith only [hu, hc]

end Virial.Crystal.Shear
