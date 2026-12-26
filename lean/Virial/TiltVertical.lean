import Virial.TiltMetric
import Virial.TiltBonds

/-!
# The vertical fiber above a projected match

For a matched label the offset correction reduces the vertical displacement
to r times the jump plus an integer multiple of 3Y. The closest nonzero
translate gives equality in the reverse triangle inequality.
-/

noncomputable section

namespace Virial.Hex.Tilt

theorem vertical_energy (k : Phase) (i : Label) : energy (V (jump k i)) = 1 := by
  rcases i with ⟨p,j⟩
  revert k p j
  decide

theorem phase_of_fiber (x y : Index) (b : Bool) (h : (center y b).1 = (center x b).1) :
    y.1 = x.1 := by
  have he (z : Index) :
      (center z b).1.1 + (center z b).1.2 = 3 * z.2.1.2 + (z.1.val : ℤ) := by
    cases b <;> simp [center,lattice,piMul,rep] <;> ring
  have hy := he y
  rw [h, he] at hy
  apply Fin.ext
  have hx : x.1.val < 3 := x.1.isLt
  have hy' : y.1.val < 3 := y.1.isLt
  omega

private theorem corrected (z u : Triple) :
    cost Y (z + (3 : ℕ) • u) (-((32 : ℕ) • z)) =
      2 * ‖(3 * Y) • embed u + r • embed z‖ ^ 2 := by
  have h3 (x : Space) : (3 : ℕ) • x = (3 : ℝ) • x := by rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]
  have h32 (x : Space) : (32 : ℕ) • x = (32 : ℝ) • x := by rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]
  rw [cost_norm, map_add, map_nsmul, map_neg, map_nsmul, h3, h32]
  have e : Y • (embed z + (3 : ℝ) • embed u) +
      (1 / 129 : ℝ) • -((32 : ℝ) • embed z) =
      (3 * Y) • embed u + r • embed z := by
    unfold Y
    module
  rw [e]

theorem at_match (k : Phase) (l : Label) :
    cost Y (V (jump k l)) (V (body true (phase false k l) l - body false k l)) = r^2 := by
  have h := corrected (V (jump k l)) 0
  rw [vertical_offset]
  rw [nsmul_zero, add_zero, map_zero, smul_zero, zero_add,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_embed, vertical_energy, Int.cast_one] at h
  linarith only [h]

theorem beyond_match (z u : Triple) (hz : energy z = 1) (hu : 1 ≤ energy u) :
    4 + r ^ 2 ≤ cost Y (z + (3 : ℕ) • u) (-((32 : ℕ) • z)) := by
  rw [corrected, ← lift_eq]
  have h₁ : ‖embed z‖ ≤ ‖embed u‖ := by
    have he : ‖embed z‖ ^ 2 ≤ ‖embed u‖ ^ 2 := by
      rw [norm_embed, norm_embed, hz]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast hu
    nlinarith only [he, norm_nonneg (embed z), norm_nonneg (embed u)]
  have hr : 0 ≤ r := by linarith only [r_bounds.1]
  have hy : 0 ≤ 3 * Y := by linarith only [Y_bound]
  have h := norm_sub_le ((3 * Y) • embed u + r • embed z) (r • embed z)
  rw [add_sub_cancel_right, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hy, abs_of_nonneg hr] at h
  have hb : (3 * Y - r) * ‖embed z‖ ≤ ‖(3 * Y) • embed u + r • embed z‖ := by
    linarith only [h, mul_le_mul_of_nonneg_left h₁ hy]
  have hp : 0 ≤ 3 * Y - r := by linarith only [Y_bound, r_bounds.2]
  have hs := pow_le_pow_left₀ (mul_nonneg hp (norm_nonneg _)) hb 2
  rw [mul_pow, norm_embed, hz, Int.cast_one] at hs
  linarith only [hs]

theorem at_neighbor (k : Phase) (l : Label) :
    cost Y (-((2 : ℕ) • V (jump k l))) (V (body true (phase false k l) l - body false k l)) =
      4 + r ^ 2 := by
  let z := V (jump k l)
  have e : -((2 : ℕ) • z) = z + (3 : ℕ) • (-z) := by abel
  rw [vertical_offset]
  change cost Y (-((2 : ℕ) • z)) (-((32 : ℕ) • z)) = _
  rw [e, corrected, map_neg, show (3 * Y) • -embed z + r • embed z =
      -((3 * Y - r) • embed z) by module, norm_neg, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, norm_embed, show energy z = 1 from vertical_energy k l,
      Int.cast_one, lift_eq]
  ring

end Virial.Hex.Tilt
