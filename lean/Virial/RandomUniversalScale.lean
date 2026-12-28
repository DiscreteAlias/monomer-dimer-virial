import Virial.RandomCubicScale

/-!
# Comparison with the graph scale for every fixed degree

The exponent α = log(1/θ) / log r lies strictly between zero and one.
Whenever c log r > 1 a subcritical weight S can be chosen with
c log S > α. Both polynomial losses in the inventory comparison are
then negligible on the scale of the maximum.
-/

noncomputable section
open Filter Topology
namespace Virial.RandomMatching

variable {r c T : ℝ}

def graphExponent (r : ℝ) : ℝ := Real.log (1 / latticeTheta r) / Real.log r

theorem graphExponent_bounds (hr : 2 < r) :
    0 < graphExponent r ∧ graphExponent r < 1 := by
  have hr₀ : 0 < r := by linarith
  have ht := latticeTheta_pos hr
  have h₁ := Real.log_pos (by linarith : 1 < r)
  have h₂ := Real.log_pos ((one_lt_div ht).mpr (latticeTheta_lt_one hr))
  have h₃ : 1 / latticeTheta r < r := by
    rw [div_lt_iff₀ ht, latticeTheta, mul_div_cancel₀ _ hr₀.ne']
    linarith [Real.sqrt_pos.mpr (by linarith : 0 < r-1)]
  exact ⟨div_pos h₂ h₁, (div_lt_one h₁).mpr (Real.log_lt_log (by positivity) h₃)⟩

theorem slope_pos_of_center (hr : 2 < r) (hc : 1 < c * Real.log r) : 0 < c := by
  have h := Real.log_pos (by linarith : 1 < r)
  exact (div_pos zero_lt_one h).trans ((div_lt_iff₀ h).mpr hc)

theorem graph_subcritical_weight (hr : 2 < r) (hc : 1 < c * Real.log r) :
    ∃ T : ℝ, 1 < T ∧ T * latticeTheta r < 1 ∧ graphExponent r < c * Real.log T := by
  have ht := latticeTheta_pos hr
  have hc₀ := slope_pos_of_center hr hc
  have h := Real.log_pos (by linarith : 1 < r)
  have hp := Real.log_pos ((one_lt_div ht).mpr (latticeTheta_lt_one hr))
  have hgap : graphExponent r / c < Real.log (1/latticeTheta r) := by
    rw [div_lt_iff₀ hc₀, graphExponent, div_lt_iff₀ h, mul_assoc]
    exact lt_mul_of_one_lt_right hp hc
  obtain ⟨x,hx,hx'⟩ := exists_between hgap
  refine ⟨Real.exp x, Real.one_lt_exp_iff.mpr
    ((div_pos (graphExponent_bounds hr).1 hc₀).trans hx), ?_, ?_⟩
  · apply (lt_div_iff₀ ht).mp
    exact (Real.exp_lt_exp.mpr hx').trans_eq (Real.exp_log (by positivity))
  · rw [Real.log_exp, mul_comm]
    exact (div_lt_iff₀ hc₀).mp hx

theorem graph_scale_lower (hr : 2 < r) :
    ∀ᶠ n : ℕ in atTop,
      latticeTheta r ^ 2 ≤ graphScale r n * (n:ℝ) ^ graphExponent r := by
  have ht := latticeTheta_pos hr
  have ha := (graphExponent_bounds hr).1
  have hlog := Real.log_pos (by linarith : 1 < r)
  have he : graphExponent r * Real.log r = -Real.log (latticeTheta r) := by
    rw [graphExponent, div_mul_cancel₀ _ hlog.ne', Real.log_div one_ne_zero ht.ne',
      Real.log_one, zero_sub]
  filter_upwards [graphCenter_log_upper hr, eventually_gt_atTop (0:ℕ)] with n hu hn
  let x := graphCenter r n
  let t := latticeTheta r
  have hx : 1 ≤ x := graphCenter_ge_one hr n
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have ht' : 0 < t := ht
  have hn' : 0 < (n:ℝ) := by positivity
  have hm : t ≤ t ^ x * (n:ℝ) ^ graphExponent r := by
    apply (Real.log_le_log_iff ht' (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow ht',Real.log_rpow hn']
    change (x-1) * Real.log r ≤ Real.log n at hu
    change graphExponent r * Real.log r = -Real.log t at he
    have hl := mul_le_mul_of_nonneg_left hu ha.le
    rw [mul_left_comm, he] at hl
    linarith only [hl]
  have hw : 1 ≤ x ^ ((1:ℝ)/4) := Real.one_le_rpow hx (by norm_num)
  calc
    _ = t * t := sq _
    _ ≤ t * (t ^ x * (n:ℝ) ^ graphExponent r) := mul_le_mul_of_nonneg_left hm ht.le
    _ = t * t ^ x * (n:ℝ) ^ graphExponent r := (mul_assoc _ _ _).symm
    _ ≤ t * x ^ ((1:ℝ)/4) * t ^ x * (n:ℝ) ^ graphExponent r := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_mul_of_one_le_right ht.le hw
    _ ≤ _ := mul_le_mul_of_nonneg_right (graphScale_bounds hr n).1 (by positivity)

theorem graph_prefix_negligible (hr : 2 < r) (hc : 0 < c) (d : ℕ) :
    Tendsto (fun n => ((logCut c n:ℝ)^d / n) / graphScale r n) atTop (𝓝 0) := by
  have ht := latticeTheta_pos hr
  have hs := (logCut_pow_small hc (sub_pos.mpr (graphExponent_bounds hr).2) d).div_const
    (latticeTheta r ^ 2)
  rw [zero_div] at hs
  have hp (n : ℕ) := graphScale_pos hr n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall fun n => div_nonneg (by positivity) (hp n).le) ?_
  filter_upwards [graph_scale_lower hr,eventually_gt_atTop (0:ℕ)] with n hn h
  have hn' : 0 < (n:ℝ) := by positivity
  rw [Real.rpow_sub hn',Real.rpow_one,div_div_eq_mul_div]
  rw [div_le_div_iff₀ (hp n) (by positivity)]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hn']
  simpa only [mul_assoc,mul_left_comm,mul_comm] using
    mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (logCut c n:ℝ)^d)

theorem graph_tail_negligible (hr : 2 < r) (hc : 0 < c) (ht : 1 < T)
    (hu : graphExponent r < c * Real.log T) (d : ℕ) :
    Tendsto (fun n => ((logCut c n:ℝ)^d / T^(logCut c n)) / graphScale r n)
      atTop (𝓝 0) := by
  have ht' := zero_lt_one.trans ht
  have hw := latticeTheta_pos hr
  have hs := ((logCut_pow_small hc (sub_pos.mpr hu) d).mul_const T).div_const
    (latticeTheta r ^ 2)
  rw [zero_mul, zero_div] at hs
  have hp (n : ℕ) := graphScale_pos hr n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall fun n => div_nonneg (by positivity) (hp n).le) ?_
  filter_upwards [graph_scale_lower hr,eventually_gt_atTop (0:ℕ)] with n hl hn
  have hn' : 0 < (n:ℝ) := by positivity
  have hv : (n:ℝ)^(c * Real.log T) ≤ T ^ logCut c n * T := logCut_pow_lower ht hn
  rw [Real.rpow_sub hn', div_div_eq_mul_div, div_mul_eq_mul_div]
  rw [div_le_div_iff₀ (hp n) (by positivity),div_mul_eq_mul_div,div_mul_eq_mul_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_le_mul hl hv (by positivity) (by have := hp n; positivity)
  simpa only [mul_assoc,mul_left_comm,mul_comm] using
    mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (logCut c n:ℝ)^d)

end Virial.RandomMatching
