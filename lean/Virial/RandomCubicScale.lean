import Virial.RandomCubicCutoff

/-! Two polynomial losses are negligible on the cubic fluctuation scale. -/
noncomputable section
open Filter Topology
namespace Virial.RandomMatching

private theorem cubic_theta_pow : (1:ℝ) < 3 * latticeTheta 3 ^ 5 := by
  have h : (804:ℝ)/1000 ≤ latticeTheta 3 := by
    rw [latticeTheta, le_div_iff₀ (by norm_num : (0:ℝ) < 3)]
    have hs : (1414:ℝ)/1000 < Real.sqrt (3-1) := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 804/1000) h 5
  linarith

theorem cubic_scale_lower :
    ∀ᶠ n : ℕ in atTop, latticeTheta 3 ^ 2 ≤ graphScale 3 n * (n:ℝ)^((1:ℝ)/5) := by
  have hr : (2:ℝ) < 3 := by norm_num
  have ht := latticeTheta_pos hr
  have hl := Real.log_pos cubic_theta_pow
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  filter_upwards [graphCenter_log_upper hr, eventually_gt_atTop (0:ℕ)] with n hu hn
  let x := graphCenter 3 n
  let t := latticeTheta 3
  have hx : 1 ≤ x := graphCenter_ge_one hr n
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have ht' : 0 < t := ht
  have hn' : 0 < (n:ℝ) := by positivity
  have hm : t ≤ t ^ x * (n:ℝ)^((1:ℝ)/5) := by
    apply (Real.log_le_log_iff ht' (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow ht',Real.log_rpow hn']
    change (x - 1) * Real.log 3 ≤ Real.log n at hu
    change 0 < Real.log 3 + 5 * Real.log t at hl
    nlinarith only [hu,mul_nonneg (sub_nonneg.mpr hx) hl.le]
  have hw : 1 ≤ x ^ ((1:ℝ)/4) := Real.one_le_rpow hx (by norm_num)
  calc
    _ = t * t := sq _
    _ ≤ t * (t ^ x * (n:ℝ)^((1:ℝ)/5)) := mul_le_mul_of_nonneg_left hm ht.le
    _ = t * t ^ x * (n:ℝ)^((1:ℝ)/5) := (mul_assoc _ _ _).symm
    _ ≤ t * x ^ ((1:ℝ)/4) * t ^ x * (n:ℝ)^((1:ℝ)/5) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_mul_of_one_le_right ht.le hw
    _ ≤ _ := mul_le_mul_of_nonneg_right (graphScale_bounds hr n).1 (by positivity)

theorem cubic_prefix_negligible (d : ℕ) :
    Tendsto (fun n => ((cubicCut n:ℝ)^d / n) / graphScale 3 n) atTop (𝓝 0) := by
  have ht := latticeTheta_pos (by norm_num : (2:ℝ) < 3)
  have hs := (logCut_pow_small cubicSlope_pos (by norm_num : (0:ℝ) < 1-1/5) d).div_const
    (latticeTheta 3 ^ 2)
  rw [zero_div] at hs
  have hp (n : ℕ) := graphScale_pos (by norm_num : (2:ℝ) < 3) n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall fun n => div_nonneg (by positivity) (hp n).le) ?_
  filter_upwards [cubic_scale_lower,eventually_gt_atTop (0:ℕ)] with n hn h
  have hn' : 0 < (n:ℝ) := by positivity
  rw [Real.rpow_sub hn',Real.rpow_one,div_div_eq_mul_div]
  rw [div_le_div_iff₀ (hp n) (by positivity)]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hn']
  simpa only [cubicCut,mul_assoc,mul_left_comm,mul_comm] using
    mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (cubicCut n:ℝ)^d)

/-- An admissible exponential weight strictly below the critical radius. -/
theorem cubic_weight_bounds :
    1 < (31:ℝ)/25 ∧ (31:ℝ)/25 * latticeTheta 3 < 1 ∧
    (1:ℝ)/5 < cubicSlope * Real.log (31/25) := by
  refine ⟨by norm_num,?_,?_⟩
  · unfold latticeTheta
    have hs : Real.sqrt ((3:ℝ)-1) ≤ 1415/1000 := Real.sqrt_le_iff.mpr (by norm_num)
    linarith
  · have hl := Real.log_lt_log (by norm_num : (0:ℝ)<2^4)
      (by norm_num : (2:ℝ)^4 < (31/25:ℝ)^13)
    rw [Real.log_pow,Real.log_pow] at hl
    norm_num only [Nat.cast_ofNat] at hl
    have h := Real.log_pos (by norm_num : (1:ℝ)<2)
    rw [cubicSlope,div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
    linarith

theorem logCut_pow_lower {T c : ℝ} (ht : 1 < T) {n : ℕ} (hn : 0 < n) :
    (n:ℝ) ^ (c * Real.log T) ≤ T ^ (logCut c n) * T := by
  have h := Real.log_pos ht
  have hn' : 0 < (n:ℝ) := by positivity
  have hp := zero_lt_one.trans ht
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow hn', Real.log_mul (by positivity) hp.ne',Real.log_pow]
  have hf : c * Real.log n < (logCut c n:ℝ) + 1 := Nat.lt_floor_add_one _
  linarith only [mul_lt_mul_of_pos_right hf h]

/-- A weight bound at 31/25 suffices even with any fixed power of the cutoff. -/
theorem cubic_tail_negligible (d : ℕ) :
    Tendsto (fun n => ((cubicCut n:ℝ)^d / ((31:ℝ)/25)^(cubicCut n)) / graphScale 3 n)
      atTop (𝓝 0) := by
  let T := (31:ℝ)/25
  let a := cubicSlope * Real.log T
  have ht : 1 < T := cubic_weight_bounds.1
  have ha : 0 < a-1/5 := sub_pos.mpr cubic_weight_bounds.2.2
  have ht' := zero_lt_one.trans ht
  have hw := latticeTheta_pos (by norm_num : (2:ℝ) < 3)
  have hs := ((logCut_pow_small cubicSlope_pos ha d).mul_const T).div_const
    (latticeTheta 3 ^ 2)
  rw [zero_mul, zero_div] at hs
  have hp (n : ℕ) := graphScale_pos (by norm_num : (2:ℝ) < 3) n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall fun n => div_nonneg (by positivity) (hp n).le) ?_
  filter_upwards [cubic_scale_lower,eventually_gt_atTop (0:ℕ)] with n hl hn
  have hn' : 0 < (n:ℝ) := by positivity
  have hu : (n:ℝ)^a ≤ T ^ cubicCut n * T := logCut_pow_lower ht hn
  rw [Real.rpow_sub hn', div_div_eq_mul_div, div_mul_eq_mul_div]
  rw [div_le_div_iff₀ (hp n) (by positivity),div_mul_eq_mul_div,div_mul_eq_mul_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_le_mul hl hu (by positivity) (by have := hp n; positivity)
  simpa only [a,T,cubicCut,mul_assoc,mul_left_comm,mul_comm] using
    mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (cubicCut n:ℝ)^d)

end Virial.RandomMatching
