import Virial.RandomStreamMaximum
import Virial.RandomVirialLaw

/-!
# Distribution of the attained maximum on the infinite product

The distribution of the supremum is the probability measure constructed
from finite maxima. This identifies the graph limit with the explicit
maximum of one infinite series of Poisson coefficients.
-/

noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
namespace Virial.RandomMatching.Inventory

variable {r : ℕ}

theorem streamSup_cdf (hr : 3 ≤ r) (x : ℝ) :
    (stream hr).real {z | streamSup r z ≤ x} = virialCDF r x := by
  letI := stream_probability hr
  let E := fun b => {z | streamMax r b z ≤ x}
  have he (b : ℕ) : MeasurableSet (E b) :=
    measurableSet_le (streamMax_measurable _ _) measurable_const
  have hm : Antitone E := by
    intro i j hij z hz
    exact (streamMax_mono r z hij).trans hz
  have hh : {z | streamSup r z ≤ x} =ᵐ[stream hr] ⋂ b, E b := by
    filter_upwards [streamMax_attained hr] with z hz
    obtain ⟨b,hb⟩ := hz
    change (streamSup r z ≤ x) = (z ∈ ⋂ i, E i)
    rw [streamMax_eq_sup r z hb,Set.mem_iInter]
    change (streamMax r b z ≤ x) = (∀ i, streamMax r i z ≤ x)
    exact propext ⟨fun hy i => (hb i).trans hy,fun hy => hy b⟩
  rw [measureReal_congr hh]
  have heq (b : ℕ) : (stream hr).real (E b) = finiteVirialCDF r (b+2) x := by
    have hE : E b = {z | virialPrefix r (b+2) (extend (streamPrefix (b+2) z)) ≤ x} := by
      ext z
      simp only [E,Set.mem_setOf_eq]
      rw [streamMax_eq r z (le_refl b)]
    rw [hE]
    exact stream_event hr (b+2) (fun v => virialPrefix r (b+2) (extend v) ≤ x)
  exact tendsto_nhds_unique (stream_inter hr E he hm)
    ((finiteVirialCDF_tendsto hr x).congr (fun b => (heq b).symm))

theorem streamSup_law (hr : 3 ≤ r) :
    (stream hr).map (streamSup r) = virialLaw hr := by
  letI := stream_probability hr
  letI := virialLaw_probability hr
  haveI : IsProbabilityMeasure ((stream hr).map (streamSup r)) :=
    Measure.isProbabilityMeasure_map (streamSup_measurable r).aemeasurable
  apply Measure.eq_of_cdf
  rw [virialLaw_cdf]
  refine StieltjesFunction.ext fun x => ?_
  rw [cdf_eq_real, map_measureReal_apply (streamSup_measurable r) measurableSet_Iic]
  exact streamSup_cdf hr x

/-- Limit of the full virial maximum in the uniform labelled graph model.
The target is a maximum over all orders on a single Poisson sequence. -/
theorem graph_virial_limit (hr : 3 ≤ r) {x : ℝ}
    (hx : ContinuousAt (cdf ((stream hr).map (streamSup r))) x) :
    Tendsto (fun n => graphVirialCDF n r x) atTop
      (𝓝 ((stream hr).real {z | streamSup r z ≤ x})) := by
  rw [streamSup_law hr,virialLaw_cdf] at hx
  rw [streamSup_cdf hr x]
  exact virial_distribution hr hx

end Virial.RandomMatching.Inventory
