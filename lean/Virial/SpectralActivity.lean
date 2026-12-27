import Virial.SpectralPressure

/-!
# The pressure germ at zero activity

The estimate `‖z‖ * B < 1` keeps each logarithm inside the disk of radius one
around one. In this disk the principal branch is analytic and the first
moment gives the coefficient of the linear term. The same integral describes
the physical real pressure and the upper half-plane pressure.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace Virial.Spectral

variable (μ : Measure ℝ) (B : ℝ)

/-- Complex pressure in the activity coordinate. -/
def activityPressure (z : ℂ) : ℂ :=
  ∫ y in Icc 0 B, Complex.log (1 + z * (y : ℂ)) / 2 ∂μ

theorem activityPressure_zero : activityPressure μ B 0 = 0 := by
  simp [activityPressure]

theorem activityPressure_eq_pressure {t : ℝ} (ht : 0 ≤ t) :
    activityPressure μ B (t : ℂ) = (pressure μ B t : ℂ) := by
  rw [activityPressure, pressure, ← integral_complex_ofReal]
  apply integral_congr_ae
  have hmem : ∀ᵐ y ∂μ.restrict (Icc 0 B), y ∈ Icc 0 B := ae_restrict_mem measurableSet_Icc
  filter_upwards [hmem] with y hy
  have hpos : 0 ≤ 1 + t * y := add_nonneg zero_le_one (mul_nonneg ht hy.1)
  change Complex.log (1 + (t : ℂ) * y) / 2 = ((Real.log (1 + t * y) / 2 : ℝ) : ℂ)
  rw [Complex.ofReal_div, Complex.ofReal_log hpos, Complex.ofReal_ofNat, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_mul]

/-- The two integrands agree before taking logarithms, so there is no
additive ambiguity from a choice of logarithm. -/
theorem V_eq_activityPressure (z : ℂ) :
    V μ B z = activityPressure μ B (-1 / z ^ 2) := by
  rw [V, activityPressure]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  change Complex.log (1 - (y : ℂ) / z ^ 2) / 2 = Complex.log (1 + -1 / z ^ 2 * y) / 2
  rw [show 1 - (y : ℂ) / z ^ 2 = 1 + -1 / z ^ 2 * y by ring]

private lemma activity_open : IsOpen {z : ℂ | ‖z‖ * B < 1} :=
  isOpen_lt (continuous_norm.mul continuous_const) continuous_const

private lemma activity_arg {z : ℂ} (hz : ‖z‖ * B < 1) {y : ℝ} (hy : y ∈ Icc 0 B) :
    1 + z * (y : ℂ) ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_of_norm_lt_one
  rw [norm_mul, Complex.norm_of_nonneg hy.1]
  exact (mul_le_mul_of_nonneg_left hy.2 (norm_nonneg z)).trans_lt hz

variable [IsProbabilityMeasure μ]

theorem activityPressure_deriv_on {U : Set ℂ} (ho : IsOpen U) {z : ℂ} (hz : z ∈ U)
    (harg : ∀ u ∈ U, ∀ y ∈ Icc 0 B, 1 + u * (y : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt (activityPressure μ B)
      (∫ y in Icc 0 B, (y : ℂ) / (1 + z * (y : ℂ)) / 2 ∂μ) z := by
  refine deriv_integral μ B (fun u y => Complex.log (1 + u * (y : ℂ)) / 2)
    (fun u y => (y : ℂ) / (1 + u * (y : ℂ)) / 2) ho hz ?_ ?_ ?_
  · intro u hu
    have hc : Continuous (fun y : ℝ => 1 + u * (y : ℂ)) :=
      continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
    exact (hc.continuousOn.clog (fun _ hy => harg u hu _ hy)).div_const 2
  · intro u hu y hy
    have hc : ContinuousAt (fun p : ℂ × ℝ => (p.2 : ℂ)) (u, y) :=
      (Complex.continuous_ofReal.comp continuous_snd).continuousAt
    have hd : ContinuousAt (fun p : ℂ × ℝ => 1 + p.1 * (p.2 : ℂ)) (u, y) :=
      continuousAt_const.add (continuous_fst.continuousAt.mul hc)
    have hn : 1 + u * (y : ℂ) ≠ 0 := Complex.slitPlane_ne_zero (harg u hu _ hy)
    exact (hc.div₀ hd hn).div_const 2
  · intro u hu y hy
    have h : HasDerivAt (fun x : ℂ => 1 + x * (y : ℂ)) (y : ℂ) u := by
      simpa only [one_mul] using ((hasDerivAt_id' u).mul_const (y : ℂ)).const_add 1
    exact (h.clog (harg u hu _ hy)).div_const 2

theorem activityPressure_deriv {z : ℂ} (hz : ‖z‖ * B < 1) :
    HasDerivAt (activityPressure μ B)
      (∫ y in Icc 0 B, (y : ℂ) / (1 + z * (y : ℂ)) / 2 ∂μ) z :=
  activityPressure_deriv_on μ B (activity_open B) hz (fun _ hu _ hy => activity_arg B hu hy)

theorem activityPressure_analytic :
    AnalyticOnNhd ℂ (activityPressure μ B) {z : ℂ | ‖z‖ * B < 1} := by
  refine DifferentiableOn.analyticOnNhd ?_ (activity_open B)
  exact fun _ hz => (activityPressure_deriv μ B hz).differentiableAt.differentiableWithinAt

theorem activityPressure_analytic_zero : AnalyticAt ℂ (activityPressure μ B) 0 :=
  activityPressure_analytic μ B 0 (by simp)

theorem activityPressure_deriv_zero :
    HasDerivAt (activityPressure μ B) (((∫ y in Icc 0 B, y ∂μ : ℝ) : ℂ) / 2) 0 := by
  rw [← integral_complex_ofReal]
  simpa only [zero_mul, add_zero, div_one, integral_div] using
    activityPressure_deriv μ B (z := 0) (by simp)

/-- Normalization at infinity in the square-root coordinate. -/
theorem V_tendsto_cobounded : Tendsto (V μ B) (Bornology.cobounded ℂ) (𝓝 0) := by
  have h : Tendsto (fun z : ℂ => -1 / z ^ 2) (Bornology.cobounded ℂ) (𝓝 0) := by
    simpa [neg_div, one_div, inv_pow] using ((tendsto_inv₀_cobounded (α := ℂ)).pow 2).neg
  have hV := (activityPressure_analytic_zero μ B).continuousAt.tendsto.comp h
  rw [activityPressure_zero] at hV
  exact hV.congr' (Eventually.of_forall fun z => (V_eq_activityPressure μ B z).symm)

end Virial.Spectral
