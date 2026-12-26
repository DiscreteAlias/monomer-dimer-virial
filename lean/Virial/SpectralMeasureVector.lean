import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.ContinuousMap.Star

/-!
# The scalar measure of a unit vector

Use real Riesz–Markov–Kakutani on the restriction of the vector state to real
functions. Positivity follows by factoring each nonnegative function as the
square of its continuous square root. The extension to complex functions then
uses only linearity and preservation of adjoints.
-/

open MeasureTheory
open scoped CompactlySupported InnerProductSpace ComplexConjugate

noncomputable section

namespace Virial.Spectral

variable {X : Type*} [TopologicalSpace X]

private def complexify (f : C(X, ℝ)) : C(X, ℂ) :=
  ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩

private lemma complexify_star (f : C(X, ℝ)) :
    star (complexify f) = complexify f := by
  apply ContinuousMap.ext
  intro x
  exact Complex.conj_ofReal (f x)

private lemma complexify_mono (L : C(X, ℂ) →ₗ[ℂ] ℂ)
    (hpos : ∀ u : C(X, ℂ), 0 ≤ (L (star u * u)).re)
    {f g : C(X, ℝ)} (h : f ≤ g) : (L (complexify f)).re ≤ (L (complexify g)).re := by
  let u : C(X, ℂ) := complexify ⟨fun x => Real.sqrt (g x - f x),
    Real.continuous_sqrt.comp (g.continuous.sub f.continuous)⟩
  have hu : star u * u = complexify g - complexify f := by
    apply ContinuousMap.ext
    intro x
    change conj (Real.sqrt (g x - f x) : ℂ) * (Real.sqrt (g x - f x) : ℂ) =
      (g x : ℂ) - (f x : ℂ)
    have hnn : 0 ≤ g x - f x := sub_nonneg.mpr (h x)
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hnn, Complex.ofReal_sub]
  have hp := hpos u
  rw [hu, map_sub, Complex.sub_re] at hp
  exact sub_nonneg.mp hp

private def realFunctional (L : C(X, ℂ) →ₗ[ℂ] ℂ)
    (hpos : ∀ u : C(X, ℂ), 0 ≤ (L (star u * u)).re) : C_c(X, ℝ) →ₚ[ℝ] ℝ where
  toFun f := (L (complexify f.toContinuousMap)).re
  map_add' f g := by
    have hadd : complexify (f + g).toContinuousMap =
        complexify f.toContinuousMap + complexify g.toContinuousMap := by
      apply ContinuousMap.ext
      intro x
      exact Complex.ofReal_add (f x) (g x)
    rw [hadd, map_add, Complex.add_re]
  map_smul' c f := by
    have hsmul : complexify (c • f).toContinuousMap =
        (c : ℂ) • complexify f.toContinuousMap := by
      apply ContinuousMap.ext
      intro x
      exact Complex.ofReal_mul c (f x)
    rw [hsmul, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rfl
  monotone' _ _ h := complexify_mono L hpos h

variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

private theorem probability_of_state (L : C(X, ℂ) →ₗ[ℂ] ℂ) (hone : L 1 = 1)
    (hstar : ∀ f : C(X, ℂ), L (star f) = conj (L f))
    (hpos : ∀ u : C(X, ℂ), 0 ≤ (L (star u * u)).re) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ∀ f : C(X, ℂ), (∫ x, f x ∂ν) = L f := by
  let Λ := realFunctional L hpos
  let ν := RealRMK.rieszMeasure Λ
  have hreal (f : C(X, ℝ)) : (∫ x, f x ∂ν) = (L (complexify f)).re :=
    RealRMK.integral_rieszMeasure Λ ⟨f, HasCompactSupport.of_compactSpace _⟩
  have hcast (f : C(X, ℝ)) : ((∫ x, f x ∂ν : ℝ) : ℂ) = L (complexify f) := by
    rw [hreal]
    apply Complex.conj_eq_iff_re.mp
    rw [← hstar, complexify_star]
  have hprob : IsProbabilityMeasure ν := by
    apply isProbabilityMeasure_iff_real.mpr
    have h := hreal 1
    have hc : complexify (1 : C(X, ℝ)) = 1 :=
      ContinuousMap.ext fun _ => Complex.ofReal_one
    change (∫ _ : X, (1 : ℝ) ∂ν) = _ at h
    rwa [integral_const, smul_eq_mul, mul_one, hc, hone, Complex.one_re] at h
  refine ⟨ν, hprob, fun f => ?_⟩
  let fr : C(X, ℝ) := ⟨fun x => (f x).re, Complex.continuous_re.comp f.continuous⟩
  let fi : C(X, ℝ) := ⟨fun x => (f x).im, Complex.continuous_im.comp f.continuous⟩
  have hf : Integrable f ν :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsplit : complexify fr + Complex.I • complexify fi = f := by
    apply ContinuousMap.ext
    intro x
    change ((f x).re : ℂ) + Complex.I * (f x).im = f x
    rw [mul_comm, Complex.re_add_im]
  calc
    (∫ x, f x ∂ν) = ((∫ x, fr x ∂ν : ℝ) : ℂ) + ((∫ x, fi x ∂ν : ℝ) : ℂ) * Complex.I :=
      (integral_re_add_im hf).symm
    _ = L f := by
      rw [hcast, hcast, mul_comm, ← smul_eq_mul, ← map_smul, ← map_add, hsplit]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A unital star representation and a unit vector determine a probability
measure representing all continuous matrix coefficients at that vector. -/
theorem vector_measure (Φ : C(X, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) {e : H} (he : ‖e‖ = 1) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧
      ∀ f : C(X, ℂ), (∫ x, f x ∂ν) = ⟪e, Φ f e⟫_ℂ := by
  let L : C(X, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ⟪e, Φ f e⟫_ℂ
      map_add' := fun f g => by rw [map_add, ContinuousLinearMap.add_apply, inner_add_right]
      map_smul' := fun c f => by
        rw [map_smul, ContinuousLinearMap.smul_apply, inner_smul_right]
        rfl }
  refine probability_of_state L ?_ ?_ ?_
  · change ⟪e, Φ 1 e⟫_ℂ = 1
    rw [map_one, ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K, he]
    simp
  · intro f
    change ⟪e, Φ (star f) e⟫_ℂ = conj ⟪e, Φ f e⟫_ℂ
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    exact (inner_conj_symm _ _).symm
  · intro u
    change 0 ≤ (⟪e, Φ (star u * u) e⟫_ℂ).re
    rw [map_mul, map_star, ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_nonneg (𝕜 := ℂ) (x := Φ u e)

end Virial.Spectral
