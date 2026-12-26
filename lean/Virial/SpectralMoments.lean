import Virial.SpectralMeasureCFC

/-!
# All moments of the squared spectral measure
-/

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Virial.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →L[ℂ] H} {e : H}

/-- Squaring the spectral parameter turns every moment into the squared
norm of the corresponding power of the operator applied to the vector. -/
theorem spectrum_moments (ha : IsSelfAdjoint A) (ν : Measure (spectrum ℂ A))
    (hν : ∀ f : C(spectrum ℂ A, ℂ), (∫ x, f x ∂ν) =
      ⟪e, (cfcHom (R := ℂ) ha.isStarNormal f) e⟫_ℂ) (k : ℕ) :
    (∫ y : ℝ, y ^ k ∂ν.map (fun x => ‖x.val‖ ^ 2)) = ‖(A ^ k) e‖ ^ 2 := by
  have hq : Measurable (fun x : spectrum ℂ A => ‖x.val‖ ^ 2) :=
    (continuous_subtype_val.norm.pow 2).measurable
  have hp : Measurable (fun y : ℝ => y ^ k) := (continuous_id.pow k).measurable
  rw [integral_map hq.aemeasurable hp.aestronglyMeasurable]
  let t := (ContinuousMap.id ℂ).restrict (spectrum ℂ A)
  have ht : cfcHom (R := ℂ) ha.isStarNormal (t ^ k) = A ^ k := by
    rw [map_pow, show cfcHom (R := ℂ) ha.isStarNormal t = A from cfcHom_id ha.isStarNormal]
  apply Complex.ofReal_injective
  calc
    ((∫ x : spectrum ℂ A, (‖x.val‖ ^ 2) ^ k ∂ν : ℝ) : ℂ) =
        ∫ x, (star (t ^ k) * t ^ k) x ∂ν := by
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change (((‖x.val‖ ^ 2) ^ k : ℝ) : ℂ) = conj (x.val ^ k) * x.val ^ k
        have hpow : (‖x.val‖ ^ 2) ^ k = ‖x.val ^ k‖ ^ 2 := by
          rw [Complex.norm_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2 k]
        rw [hpow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    _ = ((‖(A ^ k) e‖ ^ 2 : ℝ) : ℂ) := by
      rw [hν, map_mul, map_star, ht, ContinuousLinearMap.mul_apply,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl

end Virial.Spectral
