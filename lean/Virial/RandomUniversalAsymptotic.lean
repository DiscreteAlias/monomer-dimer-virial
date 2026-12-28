import Virial.RandomUniversalScale

/-!
# Asymptotic location and size of the graph fluctuation scale

Taking logarithms of the center equation gives a first-order ratio.
Substituting that ratio in the logarithmic term recovers the center up
to an additive error tending to zero. Dividing out the periodic lattice
factor gives a genuine limit for the normalization, with its constant.
-/

noncomputable section
open Filter Topology
namespace Virial.RandomMatching

variable {r : ℝ} {n : ℕ}

theorem graphCenter_log_eq (hr : 2 < r) (hn : 0 < n) :
    (graphCenter r n - 1) * Real.log r =
      Real.log n + Real.log 2 - Real.log (graphCenter r n - 1) := by
  have hr' : 0 < r := by linarith
  have hx := sub_pos.mpr (graphCenter_gt_one hr hn)
  have he := congrArg Real.log (graphCenter_eq hr n)
  rw [Real.log_mul hx.ne' (by positivity), Real.log_rpow hr',
    Real.log_mul (by norm_num) (by positivity)] at he
  linarith only [he]

theorem graphCenter_sub_ratio (hr : 2 < r) :
    Tendsto (fun n : ℕ => (graphCenter r n - 1) / Real.log n) atTop
      (𝓝 (1 / Real.log r)) := by
  have hl := Real.log_pos (by linarith : 1 < r)
  have hy : Tendsto (fun n => graphCenter r n - 1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(graphCenter_tendsto_atTop hr).eventually (eventually_ge_atTop (b+1))]
      with n hn
    linarith
  have h₁ := (isLittleO_log_rpow_rpow_atTop 1 (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero.comp hy
  simp only [Function.comp_def, Real.rpow_one] at h₁
  have h₂ : Tendsto (fun n => Real.log 2 / (graphCenter r n - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hy
  have h₃ := (h₁.sub h₂).const_add (Real.log r)
  rw [sub_zero, add_zero] at h₃
  have h₄ : Tendsto (fun n : ℕ => Real.log n / (graphCenter r n - 1))
      atTop (𝓝 (Real.log r)) := by
    refine h₃.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hx := sub_pos.mpr (graphCenter_gt_one hr hn)
    field_simp
    linarith only [graphCenter_log_eq hr hn]
  simpa only [inv_div,one_div] using h₄.inv₀ hl.ne'

theorem graphCenter_ratio (hr : 2 < r) :
    Tendsto (fun n : ℕ => graphCenter r n / Real.log n) atTop (𝓝 (1 / Real.log r)) := by
  have h : Tendsto (fun n : ℕ => 1 / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  simpa only [← add_div,sub_add_cancel,add_zero] using (graphCenter_sub_ratio hr).add h

/-- The second-order expansion, with a vanishing additive remainder. -/
theorem graphCenter_asymptotic (hr : 2 < r) :
    Tendsto (fun n : ℕ => graphCenter r n -
      (Real.log n / Real.log r - Real.log (Real.log n / Real.log r) / Real.log r +
       1 + Real.log 2 / Real.log r)) atTop (𝓝 0) := by
  have hl := Real.log_pos (by linarith : 1 < r)
  have h₁ : Tendsto (fun n : ℕ => (graphCenter r n - 1) / (Real.log n / Real.log r))
      atTop (𝓝 1) := by
    simpa only [div_div_eq_mul_div,div_mul_eq_mul_div,one_mul,div_self hl.ne'] using
      (graphCenter_sub_ratio hr).mul_const (Real.log r)
  have h₂ := (h₁.log one_ne_zero).neg.div_const (Real.log r)
  rw [Real.log_one,neg_zero,zero_div] at h₂
  refine h₂.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hn' : 0 < n := by omega
  have hx := sub_pos.mpr (graphCenter_gt_one hr hn')
  have hp := Real.log_pos (by exact_mod_cast hn : 1 < (n:ℝ))
  rw [Real.log_div hx.ne' (div_pos hp hl).ne']
  field_simp
  linarith only [graphCenter_log_eq hr hn']

/-- Eliminate the exponential dependence on the center exactly. -/
theorem graphCenter_power_exact (hr : 2 < r) (hn : 0 < n) :
    latticeTheta r ^ graphCenter r n * (n:ℝ) ^ graphExponent r =
      latticeTheta r * ((graphCenter r n - 1) / 2) ^ graphExponent r := by
  have hl := Real.log_pos (by linarith : 1 < r)
  have ht := latticeTheta_pos hr
  have hx := sub_pos.mpr (graphCenter_gt_one hr hn)
  have hn' : 0 < (n:ℝ) := by positivity
  have he : graphExponent r * Real.log r = -Real.log (latticeTheta r) := by
    rw [graphExponent, div_mul_cancel₀ _ hl.ne', Real.log_div one_ne_zero ht.ne',
      Real.log_one, zero_sub]
  refine Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) ?_
  rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow ht,Real.log_rpow hn',
    Real.log_mul ht.ne' (by positivity),Real.log_rpow (by positivity),
    Real.log_div hx.ne' (by norm_num)]
  have h := congrArg (fun t => graphExponent r * t) (graphCenter_log_eq hr hn)
  dsimp only at h
  rw [mul_left_comm,he] at h
  linarith only [h]

/-- Normalization with the oscillating lattice term removed. -/
theorem graphScale_asymptotic (hr : 2 < r) :
    Tendsto (fun n : ℕ => graphScale r n * (n:ℝ) ^ graphExponent r /
      (latticePeak r (graphCenter r n) * (Real.log n) ^ (graphExponent r + 1/4))) atTop
      (𝓝 (2 * latticeTheta r * (1 / Real.log r) ^ ((1:ℝ)/4) *
        (1 / Real.log r / 2) ^ graphExponent r)) := by
  have h₁ := (graphCenter_ratio hr).rpow_const (p := (1:ℝ)/4) (.inr (by norm_num))
  have h₂ := ((graphCenter_sub_ratio hr).div_const 2).rpow_const
    (p := graphExponent r) (.inr (graphExponent_bounds hr).1.le)
  refine ((h₁.const_mul (2 * latticeTheta r)).mul h₂).congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hn' : 0 < n := by omega
  have hx := graphCenter_gt_one hr hn'
  have hx' := sub_pos.mpr hx
  have hx₀ := zero_lt_one.trans hx
  have hp := Real.log_pos (by exact_mod_cast hn : 1 < (n:ℝ))
  have hg := latticePeak_pos hr (graphCenter r n)
  rw [div_right_comm (graphCenter r n - 1), Real.div_rpow hx₀.le hp.le,
    Real.div_rpow (by positivity) hp.le, Real.rpow_add hp,graphScale]
  rw [show 2 * graphCenter r n ^ ((1:ℝ)/4) * latticeTheta r ^ graphCenter r n *
    latticePeak r (graphCenter r n) * (n:ℝ) ^ graphExponent r =
    2 * graphCenter r n ^ ((1:ℝ)/4) * latticePeak r (graphCenter r n) *
      (latticeTheta r ^ graphCenter r n * (n:ℝ) ^ graphExponent r) by ring,
    graphCenter_power_exact hr hn']
  field_simp <;> ring

end Virial.RandomMatching
