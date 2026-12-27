import Virial.RootLaw
import Virial.SpectralGerm

/-!
# The pressure germ seen from infinity

Near infinity the density coordinate obtained from the path tree
coincides with the logarithmic derivative in the activity coordinate.
The same local analytic inverse works throughout this neighborhood.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Virial.Spectral.RootLaw

variable {X : Type*} [DecidableEq X] {G : SimpleGraph X} [G.LocallyFinite]
  {n : ℕ} {r : X} {A : TreeSpace X →L[ℂ] TreeSpace X} {μ : Measure ℝ}

theorem activity_density (h : RootLaw G r n A μ) {z : ℂ} (hz : 0 < z.im)
    (hb : ‖-1 / z ^ 2‖ * (4 * n : ℝ) < 1) :
    activityDensity μ (4 * n) (-1 / z ^ 2) = g A z := by
  letI := h.probability
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  let u : ℂ → ℂ := fun w => -1 / w ^ 2
  have hu : HasDerivAt u (2 / z ^ 3) z := by
    convert (hasDerivAt_const z (-1 : ℂ)).fun_div (hasDerivAt_pow 2 z)
      (pow_ne_zero _ hn) using 1
    norm_num
    field_simp
  have hp := (activityPressure_analytic μ (4 * n) (u z) hb).differentiableAt.hasDerivAt
  have hv : V μ (4 * n) = activityPressure μ (4 * n) ∘ u :=
    funext (V_eq_activityPressure μ (4 * n))
  have hd := h.derivative hz
  rw [hv] at hd
  have he := (hp.comp z hu).unique hd
  change deriv (activityPressure μ (4 * n)) (-1 / z ^ 2) * (2 / z ^ 3) = -(g A z / z) at he
  calc
    _ = -z * (deriv (activityPressure μ (4 * n)) (-1 / z ^ 2) * (2 / z ^ 3)) := by
      unfold activityDensity
      field_simp
    _ = _ := by rw [he]; field_simp

theorem germ (h : RootLaw G r n A μ) :
    ∃ M : ℂ → ℂ, AnalyticAt ℂ M 0 ∧ M 0 = 0 ∧
      ∀ᶠ z in Bornology.cobounded ℂ, 0 < z.im → M (g A z) = V μ (4 * n) z := by
  letI := h.probability
  have hm : 0 < ∫ y in Icc 0 (4 * (n : ℝ)), y ∂μ := by rw [h.moment]; positivity
  obtain ⟨M, ha, hzero, he⟩ := pressure_germ μ (4 * n) hm
  have ht : Tendsto (fun z : ℂ => -1 / z ^ 2) (Bornology.cobounded ℂ) (𝓝 0) := by
    simpa [neg_div, one_div, inv_pow] using ((tendsto_inv₀_cobounded (α := ℂ)).pow 2).neg
  have hb : ∀ᶠ u : ℂ in 𝓝 0, ‖u‖ * (4 * (n : ℝ)) < 1 :=
    (continuousAt_id.norm.mul continuousAt_const).eventually
      (gt_mem_nhds (by simp))
  refine ⟨M, ha, hzero, ?_⟩
  filter_upwards [ht.eventually he, ht.eventually hb] with z hz hb'
  intro hpos
  rw [← h.activity_density hpos hb', V_eq_activityPressure]
  exact hz

end Virial.Spectral.RootLaw
