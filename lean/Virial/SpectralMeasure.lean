import Virial.SpectralMoments
import Virial.SpectralMeasureVector

/-!
# The squared spectral measure of an odd Green function

Push the vector measure on the complex spectrum forward by the squared
modulus. The norm bound gives compact support, while the scalar resolvent
identity and oddness give the density transform.
-/

open MeasureTheory Set

namespace Virial.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Spectral representation in the real variable used by the pressure kernel. -/
theorem represent {A : H →L[ℂ] H} {e : H} {B : ℝ} (ha : IsSelfAdjoint A)
    (he : ‖e‖ = 1) (hb : ‖A‖ ≤ B)
    (hodd : ∀ z : ℂ, z.im ≠ 0 → green A e (-z) = -green A e z) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Icc 0 (B ^ 2))ᶜ = 0 ∧
      (∫ y in Icc 0 (B ^ 2), y ∂μ) = ‖A e‖ ^ 2 ∧
      (∀ k : ℕ, (∫ y : ℝ, y ^ k ∂μ) = ‖(A ^ k) e‖ ^ 2) ∧
      ∀ z : ℂ, 0 < z.im →
        1 - z * green A e z = ∫ y in Icc 0 (B ^ 2), Pressure.kernel z y ∂μ := by
  letI : Nontrivial H := ⟨⟨e, 0, by
    intro h
    rw [h, norm_zero] at he
    exact zero_ne_one he⟩⟩
  obtain ⟨ν, hprob, hν⟩ := vector_measure (cfcHom (R := ℂ) ha.isStarNormal) he
  letI : IsProbabilityMeasure ν := hprob
  let q : spectrum ℂ A → ℝ := fun x => ‖x.val‖ ^ 2
  have hq : Measurable q := (continuous_subtype_val.norm.pow 2).measurable
  have hbound (x : spectrum ℂ A) : q x ∈ Icc 0 (B ^ 2) :=
    ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _)
      ((spectrum.norm_le_norm_of_mem x.property).trans hb) 2⟩
  have hs : ν.map q (Icc 0 (B ^ 2))ᶜ = 0 := by
    have hempty : q ⁻¹' (Icc 0 (B ^ 2))ᶜ = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => hx (hbound x)
    rw [Measure.map_apply hq measurableSet_Icc.compl, hempty, measure_empty]
  have hr : (ν.map q).restrict (Icc 0 (B ^ 2)) = ν.map q :=
    Measure.restrict_eq_self_of_ae_mem hs
  refine ⟨ν.map q, Measure.isProbabilityMeasure_map hq.aemeasurable, hs, ?_, spectrum_moments ha ν hν, ?_⟩
  · rw [hr]
    exact (integral_map (μ := ν) (f := fun y : ℝ => y) hq.aemeasurable
      measurable_id.aestronglyMeasurable).trans (spectrum_moment ha ν hν)
  · intro z hz
    have hk : Measurable (Pressure.kernel z) :=
      Complex.continuous_ofReal.measurable.div
        (Complex.continuous_ofReal.measurable.sub measurable_const)
    rw [hr, integral_map hq.aemeasurable hk.aestronglyMeasurable]
    exact spectrum_transform ha he ν hν hz.ne' (hodd z hz.ne')

end Virial.Spectral
