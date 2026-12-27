import Virial.RandomLoopMean

/-! Uniform control of the matching ratio on any fixed initial segment. -/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching

variable {n r i : ℕ}

namespace Loop

/-- Every one-side success that fails on the other side maps injectively
to one of the bad sets on that side. -/
theorem count_union (p : Pairing n r) (i : ℕ) :
    stubCount p i ≤ n.choose i * r^i ∧
      n.choose i * r^i + n.choose i * r^i ≤ (r*n).choose i + stubCount p i := by
  let G := stubSets (Equiv.refl (Fin n × Fin r)) i
  let D := (univ : Finset (Fin n × Fin r)).powersetCard i
  let M := stubSets p i
  have hG : G.card = n.choose i * r^i := stubCount_refl n r i
  have hD : D.card = (r*n).choose i := by simp [D, card_powersetCard, Nat.mul_comm n r]
  have hMG : M ⊆ G := by
    intro s hs
    obtain ⟨hc, hl, _⟩ := mem_stubSets.mp hs
    exact mem_stubSets.mpr ⟨hc, hl, hl⟩
  have hGD : G ⊆ D := by
    intro s hs
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_stubSets.mp hs).1⟩
  have hinj : Function.Injective (fun s : Finset (Fin n × Fin r) => s.image p) := by
    intro s t h
    have he := congrArg (fun u : Finset (Fin n × Fin r) => u.image p.symm) h
    simpa [image_image, Function.comp_def] using he
  have hsub : (G \ M).image (fun s => s.image p) ⊆ D \ G := by
    intro u hu
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hu
    obtain ⟨hsG, hsM⟩ := mem_sdiff.mp hs
    obtain ⟨hc, hl, _⟩ := mem_stubSets.mp hsG
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
    · rw [card_image_of_injective _ p.injective, hc]
    · intro h
      exact hsM (mem_stubSets.mpr ⟨hc, hl, (stubDistinct_image p s).mp (mem_stubSets.mp h).2.1⟩)
  have hb := card_le_card hsub
  rw [card_image_of_injective _ hinj, card_sdiff_of_subset hMG, card_sdiff_of_subset hGD] at hb
  have hm := card_le_card hMG
  have hg := card_le_card hGD
  change M.card ≤ _ ∧ _ ≤ (r*n).choose i + M.card
  rw [← hG, ← hD]
  omega

private theorem desc_lower (hn : 0 < n) (hi : i ≤ n) :
    (1 - (i : ℝ)^2 / n) * (n : ℝ)^i ≤ (n.descFactorial i : ℝ) := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hu : (i : ℝ) / n ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hi)
  have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -((i : ℝ) / n)) i
  calc
    _ = (1 + (i : ℝ) * (-((i : ℝ) / n))) * (n : ℝ)^i := by ring
    _ ≤ (1 + -((i : ℝ) / n))^i * (n : ℝ)^i :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _ = ((n : ℝ) - i)^i := by
      rw [← mul_pow, add_mul, one_mul, neg_mul, div_mul_cancel₀ _ hp.ne', sub_eq_add_neg]
    _ ≤ _ := by
      rw [← Nat.cast_sub hi]
      exact_mod_cast le_trans (Nat.pow_le_pow_left
        (show n-i ≤ n+1-i by omega) i) (Nat.pow_sub_le_descFactorial n i)

private theorem rows_lower (r : ℕ) (hn : 0 < n) (hi : i ≤ n)
    (hy : (i : ℝ)^2 / n ≤ 1/2) :
    (1 - (i : ℝ)^2 / n) * ((r*n).choose i : ℝ) ≤ (n.choose i : ℝ) * (r : ℝ)^i := by
  have hf : 0 < (i.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  apply (mul_le_mul_iff_right₀ hf).mp
  calc
    _ = (1 - (i : ℝ)^2 / n) * ((r*n).descFactorial i : ℝ) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      ring
    _ ≤ (1 - (i : ℝ)^2 / n) * ((r*n : ℕ) : ℝ)^i :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.descFactorial_le_pow (r*n) i) (by linarith)
    _ = (1 - (i : ℝ)^2 / n) * (n : ℝ)^i * (r : ℝ)^i := by
      rw [Nat.cast_mul, mul_pow]
      ring
    _ ≤ (n.descFactorial i : ℝ) * (r : ℝ)^i :=
      mul_le_mul_of_nonneg_right (desc_lower hn hi) (by positivity)
    _ = _ := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      ring

private theorem ratio_bound {m d D y : ℝ} (hd : 0 < d) (hm : m ≤ d)
    (hu : d+d ≤ D+m) (hl : (1-y)*D ≤ d) (hy : y ≤ 1/2) (hy0 : 0 ≤ y) :
    |1 - m*D/d^2| ≤ 2*y := by
  have hde : d ≤ D := by linarith
  have hD := hd.le.trans hde
  have hD2 : D ≤ 2*d := by linarith [mul_le_mul_of_nonneg_right hy hD]
  have he : D-d ≤ 2*y*d := by linarith [mul_le_mul_of_nonneg_left hD2 hy0]
  have hsq := mul_le_mul he (by linarith : D-d ≤ d) (sub_nonneg.mpr hde)
    (by positivity : 0 ≤ 2*y*d)
  rw [abs_sub_comm, abs_le, le_sub_iff_add_le, sub_le_iff_le_add,
    le_div_iff₀ (pow_pos hd 2), div_le_iff₀ (pow_pos hd 2)]
  constructor
  · have hlow := mul_le_mul_of_nonneg_right (by linarith : 2*d-D ≤ m) hD
    linarith only [hsq, hlow]
  · linarith only [mul_le_mul_of_nonneg_right hm hD, mul_le_mul_of_nonneg_right he hd.le]

end Loop

/-- Every labelled pairing has small relative error on the initial grid. -/
theorem pairRatio_collision (hr : 0 < r) (hn : 0 < n) (hi : i ≤ n)
    (hy : (i : ℝ)^2 / n ≤ 1/2) (p : Pairing n r) :
    |1 - pairRatio p i| ≤ 2 * ((i : ℝ)^2 / n) := by
  have hnc : 0 < (n.choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hi)
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hrati : pairRatio p i =
      (stubCount p i : ℝ) * ((r*n).choose i : ℝ) / ((n.choose i : ℝ) * (r : ℝ)^i)^2 := by
    rw [pairRatio_formula hr hi, scale]
    field_simp <;> ring
  rw [hrati]
  obtain ⟨hm,hu⟩ := Loop.count_union p i
  exact Loop.ratio_bound (by positivity) (by exact_mod_cast hm) (by exact_mod_cast hu)
    (Loop.rows_lower r hn hi hy) hy (by positivity)

end Virial.RandomMatching
