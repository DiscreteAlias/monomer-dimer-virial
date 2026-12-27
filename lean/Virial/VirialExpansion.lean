import Virial.RealValues
import Virial.RealExpansion

/-!
# The virial expansion of the thermodynamic pressure

One real coefficient sequence represents the pressure at small physical
densities and gives the complex germ required at any sufficiently distant
upper-half-plane starting point.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace Virial.Spectral

open Virial.Pressure

variable {X : Type*} [DecidableEq X] {G : SimpleGraph X} [G.LocallyFinite]
  {n : ℕ} {r : X} {A : TreeSpace X →L[ℂ] TreeSpace X} {μ : Measure ℝ}

structure VirialExpansion (A : TreeSpace X →L[ℂ] TreeSpace X) (μ : Measure ℝ)
    (B : ℝ) (m : ℕ → ℝ) : Prop where
  radius_pos : 0 < Signs.radiusOf m
  activity : ∀ᶠ z in 𝓝 0,
    (pressureSeries m).sum (activityDensity μ B z) = activityPressure μ B z
  physical : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    (pressureSeries m).sum (rho μ B t : ℂ) = (pressure μ B t : ℂ)
  start : ∀ᶠ z in Bornology.cobounded ℂ, 0 < z.im →
    (pressureSeries m).sum ∘ g A =ᶠ[𝓝 z] V μ B

theorem RootLaw.expansion (law : RootLaw G r n A μ) :
    ∃ m : ℕ → ℝ, VirialExpansion A μ (4 * n) m := by
  letI := law.probability
  obtain ⟨M, ha, _, he⟩ := pressure_germ μ (4 * n) law.moment_pos
  obtain ⟨m, hr, hm⟩ := real_expansion ha (law.real_values he)
  have hsum : (pressureSeries m).sum =ᶠ[𝓝 0] M := by
    filter_upwards [hm.eventually_hasSum] with z hz
    rw [zero_add] at hz
    exact hz.tsum_eq
  have hc := (activityDensity_analytic_zero μ (4 * n)).continuousAt.tendsto
  rw [activityDensity_zero] at hc
  have pact : ∀ᶠ z in 𝓝 0, (pressureSeries m).sum (activityDensity μ (4 * n) z) =
      activityPressure μ (4 * n) z := by
    filter_upwards [hc.eventually hsum, he] with z h1 h2
    exact h1.trans h2
  have hb : ∀ᶠ u : ℂ in 𝓝 0, ‖u‖ * (4 * (n : ℝ)) < 1 :=
    (continuousAt_id.norm.mul continuousAt_const).eventually (gt_mem_nhds (by simp))
  refine ⟨m, hr, pact, ?_, ?_⟩
  · have ht : Tendsto Complex.ofReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [ht.eventually pact, ht.eventually hb, self_mem_nhdsWithin] with t heq hs htpos
    have hp : 0 < t := htpos
    rw [← law.density_point hp hs, heq, activityPressure_eq_pressure μ _ hp.le]
  · have hinf : Tendsto (fun z : ℂ => -1 / z ^ 2) (Bornology.cobounded ℂ) (𝓝 0) := by
      simpa [neg_div, one_div, inv_pow] using ((tendsto_inv₀_cobounded (α := ℂ)).pow 2).neg
    filter_upwards [hinf.eventually (pact.and hb).eventually_nhds] with z hz
    intro hup
    have hn : z ≠ 0 := by rintro rfl; simp at hup
    have hc' : ContinuousAt (fun w : ℂ => -1 / w ^ 2) z :=
      continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero _ hn)
    have ho : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [hc'.eventually hz, ho.mem_nhds hup] with w hs hw
    rw [Function.comp_apply, ← law.activity_density hw hs.2, hs.1, V_eq_activityPressure]

end Virial.Spectral
