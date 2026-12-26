import Virial.PressureGerm
import Virial.SpectralConsequences
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Reality of the local equation of state

Small positive activities give nonzero real densities accumulating at
the origin. The complex analytic pressure germ takes real values there.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace Virial.Spectral.RootLaw

variable {X : Type*} [DecidableEq X] {G : SimpleGraph X} [G.LocallyFinite]
  {n : ℕ} {r : X} {A : TreeSpace X →L[ℂ] TreeSpace X} {μ : Measure ℝ}

theorem density_point (h : RootLaw G r n A μ) {t : ℝ} (ht : 0 < t)
    (hb : ‖(t : ℂ)‖ * (4 * n : ℝ) < 1) :
    activityDensity μ (4 * n) (t : ℂ) = (rho μ (4 * n) t : ℂ) := by
  have he : -1 / point t ^ 2 = (t : ℂ) := by
    rw [point, div_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt ht.le,
      div_div_eq_mul_div]
    ring
  have hd := h.activity_density (point_upper ht) (by rw [he]; exact hb)
  rw [he, h.density ht] at hd
  exact hd

theorem density_punctured (h : RootLaw G r n A μ) :
    Tendsto (activityDensity μ (4 * n)) (𝓝[≠] (0 : ℂ)) (𝓝[≠] 0) := by
  letI := h.probability
  have ha := activityDensity_analytic_zero μ (4 * n)
  have hc := ha.continuousAt.tendsto
  rw [activityDensity_zero] at hc
  refine tendsto_nhdsWithin_iff.mpr ⟨hc.mono_left nhdsWithin_le_nhds, ?_⟩
  refine ha.eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
  intro he
  have hz : activityDensity μ (4 * n) =ᶠ[𝓝 0] (fun _ => 0) := he
  have hd := hz.deriv_eq
  rw [(activityDensity_deriv_zero μ (4 * n)).deriv, deriv_const] at hd
  exact (Complex.ofReal_ne_zero.mpr h.moment_pos.ne') hd

theorem real_values (h : RootLaw G r n A μ) {M : ℂ → ℂ}
    (he : ∀ᶠ z in 𝓝 0, M (activityDensity μ (4 * n) z) = activityPressure μ (4 * n) z) :
    ∃ᶠ x in 𝓝[≠] (0 : ℂ), x.im = 0 ∧ (M x).im = 0 := by
  have ht : Tendsto Complex.ofReal (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) := by
    have ht' : Tendsto Complex.ofReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using Complex.continuous_ofReal.continuousWithinAt
        (s := Ioi (0 : ℝ)) (x := 0)
    refine tendsto_nhdsWithin_iff.mpr ⟨ht', ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact Complex.ofReal_ne_zero.mpr (show 0 < t from ht).ne'
  have hb : ∀ᶠ u : ℂ in 𝓝 0, ‖u‖ * (4 * (n : ℝ)) < 1 :=
    (continuousAt_id.norm.mul continuousAt_const).eventually (gt_mem_nhds (by simp))
  intro bad
  have hbad := (h.density_punctured.comp ht).eventually bad
  have ht' := ht.mono_right nhdsWithin_le_nhds
  obtain ⟨t, hneg, heq, hsmall, htpos⟩ :=
    (hbad.and ((ht'.eventually he).and ((ht'.eventually hb).and self_mem_nhdsWithin))).exists
  have hp : 0 < t := htpos
  apply hneg
  change (activityDensity μ (4 * n) (t : ℂ)).im = 0 ∧
    (M (activityDensity μ (4 * n) (t : ℂ))).im = 0
  rw [heq, activityPressure_eq_pressure μ _ hp.le, h.density_point hp hsmall]
  exact ⟨rfl, rfl⟩

end Virial.Spectral.RootLaw
