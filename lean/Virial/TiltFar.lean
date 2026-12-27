import Virial.TiltMetric
import Virial.TiltBonds

/-!
# Projected separation in the tilted lift

Work with the length before the final division by √2. For either
projection a single reverse triangle inequality accounts for both offsets.
The horizontal estimate applies from squared raw length two, the vertical
estimate from squared raw length nine. A unit vertical component retains
at least the matching edge's vertical cost.
-/

noncomputable section

namespace Virial.Hex.Tilt

private def len (z : Triple) := Real.sqrt 2 * ‖embed z‖

private theorem len_nonneg (z : Triple) : 0 ≤ len z :=
  mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _)

private theorem len_sq (z : Triple) : len z ^ 2 = (energy z : ℝ) := by
  rw [len, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_embed]
  ring

private theorem len_sub (z w : Triple) : len (z - w) ≤ len z + len w := by
  unfold len
  rw [map_sub, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.sqrt_nonneg 2)

private theorem body_energy :
    ∀ (c : Bool) (k : Phase) (p : Bool) (i : Phase),
      energy (H (body c k (p,i))) ≤ 129 ^ 2 ∧
      energy (V (body c k (p,i))) ≤ 16 ^ 2 := by
  decide +kernel

private theorem body_len (c : Bool) (k : Phase) (i : Label) :
    len (H (body c k i)) ≤ 129 ∧ len (V (body c k i)) ≤ 16 := by
  have hh : (energy (H (body c k i)) : ℝ) ≤ 129 ^ 2 := by
    exact_mod_cast (body_energy c k i.1 i.2).1
  have hv : (energy (V (body c k i)) : ℝ) ≤ 16 ^ 2 := by
    exact_mod_cast (body_energy c k i.1 i.2).2
  rw [← len_sq] at hh hv
  constructor
  · nlinarith only [hh]
  · nlinarith only [hv]

private theorem offset_bounds (k m : Phase) (b c : Bool) (i j : Label) :
    len (H (body c m j - body b k i)) ≤ 258 ∧
    len (V (body c m j - body b k i)) ≤ 32 := by
  rw [map_sub, map_sub]
  obtain ⟨h₁, v₁⟩ := body_len b k i
  obtain ⟨h₂, v₂⟩ := body_len c m j
  constructor
  · exact (len_sub _ _).trans (by linarith only [h₁, h₂])
  · exact (len_sub _ _).trans (by linarith only [v₁, v₂])

private theorem projection_bound {a t m n : ℝ} {z w : Triple}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hz : m ^ 2 ≤ (energy z : ℝ))
    (hw : len w ≤ n) (h : t + n / 129 ≤ a * m) : t ^ 2 ≤ cost a z w := by
  rw [← len_sq] at hz
  have hm : m ≤ len z := by nlinarith only [hz, len_nonneg z]
  have h₀ := norm_sub_le (a • embed z + (1/129 : ℝ) • embed w) ((1/129 : ℝ) • embed w)
  rw [add_sub_cancel_right, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ha, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/129)] at h₀
  have h₁ := mul_le_mul_of_nonneg_left h₀ (Real.sqrt_nonneg 2)
  have h₂ := mul_le_mul_of_nonneg_left hm ha
  unfold len at hw h₂
  have h₃ : t ≤ Real.sqrt 2 * ‖a • embed z + (1/129 : ℝ) • embed w‖ := by
    linarith only [h, hw, h₁, h₂]
  have hs := pow_le_pow_left₀ ht h₃ 2
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hs
  rw [cost_norm]
  exact hs

private theorem cost_ge_zero (a : ℝ) (z w : Triple) : 0 ≤ cost a z w := by
  rw [cost_norm]
  exact mul_nonneg zero_le_two (sq_nonneg _)

/-- Large horizontal jumps separate the sites regardless of height. -/
theorem far (x y : Index) (b c : Bool) (i j : Label)
    (h : 2 ≤ energy (H (center y c - center x b))) :
    3 ≤ dist (place (x,b,i)) (place (y,c,j)) ^ 2 := by
  have hg : (2 : ℝ) ≤ energy (H (center y c - center x b)) := by exact_mod_cast h
  have hh : (5/2 : ℝ) ^ 2 ≤
      cost P (H (center y c - center x b)) (H (body c y.1 j - body b x.1 i)) := by
    refine projection_bound (m := 141/100) (by linarith only [P_bound]) (by norm_num)
      ?_ (offset_bounds x.1 y.1 b c i j).1 ?_
    · linarith only [hg]
    · linarith only [P_bound]
  have ht : (5/2 : ℝ) ^ 2 ≤ 2 * dist (place (x,b,i)) (place (y,c,j)) ^ 2 := by
    rw [metric]
    exact le_add_of_le_of_nonneg hh (cost_ge_zero _ _ _)
  linarith only [ht]

/-- A nonzero multiple of three in the vertical plane suffices by itself. -/
theorem high (x y : Index) (b c : Bool) (i j : Label)
    (h : 9 ≤ energy (V (center y c - center x b))) :
    3 ≤ dist (place (x,b,i)) (place (y,c,j)) ^ 2 := by
  have hg : (9 : ℝ) ≤ energy (V (center y c - center x b)) := by exact_mod_cast h
  have hv : (49/20 : ℝ) ^ 2 ≤
      cost Y (V (center y c - center x b)) (V (body c y.1 j - body b x.1 i)) := by
    refine projection_bound (m := 3) (by linarith only [Y_bound]) (by norm_num)
      ?_ (offset_bounds x.1 y.1 b c i j).2 ?_
    · linarith only [hg]
    · linarith only [Y_bound]
  have ht : (49/20 : ℝ) ^ 2 ≤ 2 * dist (place (x,b,i)) (place (y,c,j)) ^ 2 := by
    rw [metric]
    exact le_add_of_nonneg_of_le (cost_ge_zero _ _ _) hv
  linarith only [ht]

/-- Any nonzero vertical jump retains at least the cost r². -/
theorem low (x y : Index) (i j : Label)
    (h : 1 ≤ energy (V (center y true - center x false))) :
    r ^ 2 ≤ cost Y (V (center y true - center x false))
      (V (body true y.1 j - body false x.1 i)) := by
  refine projection_bound (m := 1) (by linarith only [Y_bound]) (by linarith only [r_bounds.1])
    ?_ (offset_bounds x.1 y.1 false true i j).2 ?_
  · rw [one_pow]
    exact_mod_cast h
  · rw [Y, mul_one, add_comm]

end Virial.Hex.Tilt
