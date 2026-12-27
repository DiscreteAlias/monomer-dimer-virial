import Virial.SpectralActivity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# Analytic inversion at zero density

The density has a nonzero linear coefficient exactly when the squared
spectral measure has positive first moment. Its local inverse converts
the analytic pressure in activity to the pressure germ in density.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace Virial.Spectral

variable (μ : Measure ℝ) (B : ℝ)

/-- Density as a function of complex activity near the origin. -/
def activityDensity (z : ℂ) : ℂ := 2 * z * deriv (activityPressure μ B) z

theorem activityDensity_zero : activityDensity μ B 0 = 0 := by
  simp [activityDensity]

variable [IsProbabilityMeasure μ]

theorem activityDensity_analytic :
    AnalyticOnNhd ℂ (activityDensity μ B) {z : ℂ | ‖z‖ * B < 1} := by
  intro z hz
  have hc : AnalyticAt ℂ (fun _ : ℂ => (2 : ℂ)) z := analyticAt_const
  exact (hc.mul analyticAt_id).mul ((activityPressure_analytic μ B z hz).deriv)

theorem activityDensity_analytic_zero : AnalyticAt ℂ (activityDensity μ B) 0 :=
  activityDensity_analytic μ B 0 (by simp)

/-- The first moment is the slope at zero activity. -/
theorem activityDensity_deriv_zero :
    HasDerivAt (activityDensity μ B) ((∫ y in Icc 0 B, y ∂μ : ℝ) : ℂ) 0 := by
  have h := ((hasDerivAt_id' (0 : ℂ)).const_mul (2 : ℂ)).mul
    (activityPressure_analytic_zero μ B).deriv.differentiableAt.hasDerivAt
  convert h using 1
  rw [(activityPressure_deriv_zero μ B).deriv]
  ring

/-- A positive moment produces the virial germ by analytic local inversion. -/
theorem pressure_germ (hm : 0 < ∫ y in Icc 0 B, y ∂μ) :
    ∃ M : ℂ → ℂ, AnalyticAt ℂ M 0 ∧ M 0 = 0 ∧
      ∀ᶠ z in 𝓝 0, M (activityDensity μ B z) = activityPressure μ B z := by
  have ha := activityDensity_analytic_zero μ B
  have hn : deriv (activityDensity μ B) 0 ≠ 0 := by
    rw [(activityDensity_deriv_zero μ B).deriv]
    exact Complex.ofReal_ne_zero.mpr hm.ne'
  let r := ha.hasStrictDerivAt.localInverse _ _ _ hn
  have hr : AnalyticAt ℂ r (activityDensity μ B 0) := ha.analyticAt_localInverse hn
  have hinv : ∀ᶠ z in 𝓝 0, r (activityDensity μ B z) = z :=
    ha.hasStrictDerivAt.eventually_left_inverse hn
  have hr0 := hinv.self_of_nhds
  rw [activityDensity_zero] at hr hr0
  refine ⟨activityPressure μ B ∘ r,
    (activityPressure_analytic_zero μ B).comp_of_eq hr hr0, ?_, ?_⟩
  · rw [Function.comp_apply, hr0, activityPressure_zero]
  · exact hinv.mono fun _ h => congrArg (activityPressure μ B) h

end Virial.Spectral
