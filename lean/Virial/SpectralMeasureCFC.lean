import Virial.Green
import Virial.SpectralMeasureUnit
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Tactic.FieldSimp

/-!
# Squaring the spectral parameter

For a self-adjoint operator the spectral parameter is real, so its squared
modulus equals its square. Pair the two resolvent functions at opposite
arguments before taking the vector coefficient.
-/

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace Virial.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →L[ℂ] H} {e : H} {z : ℂ}

private lemma sub_spectrum_ne (ha : IsSelfAdjoint A) (hz : z.im ≠ 0)
    (x : spectrum ℂ A) : z - x.val ≠ 0 :=
  sub_ne_zero.mpr fun h => hz (h.symm ▸ ha.im_eq_zero_of_mem_spectrum x.property)

private lemma resolvent_function (ha : IsSelfAdjoint A) (hz : z.im ≠ 0) :
    ∃ r : C(spectrum ℂ A, ℂ), (∀ x, r x = (z - x.val)⁻¹) ∧
      cfcHom (R := ℂ) ha.isStarNormal r = resolvent A z := by
  let r : C(spectrum ℂ A, ℂ) := ⟨fun x => (z - x.val)⁻¹,
    (continuous_const.sub continuous_subtype_val).inv₀ (sub_spectrum_ne ha hz)⟩
  let t := (ContinuousMap.id ℂ).restrict (spectrum ℂ A)
  have hmul : r * (algebraMap ℂ C(spectrum ℂ A, ℂ) z - t) = 1 := by
    apply ContinuousMap.ext
    intro x
    rw [ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.algebraMap_apply,
      smul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (sub_spectrum_ne ha hz x)
  have heq := congrArg (cfcHom (R := ℂ) ha.isStarNormal) hmul
  dsimp only [t] at heq
  rw [map_mul, map_sub, AlgHomClass.commutes, cfcHom_id, map_one] at heq
  exact ⟨r, fun _ => rfl, left_inv_eq_right_inv heq
    (Ring.mul_inverse_cancel _ (resolvent_unit ha hz))⟩

private lemma kernel_identity {w : ℂ} (hw : conj w = w)
    (hp : z - w ≠ 0) (hm : -z - w ≠ 0) :
    Pressure.kernel z (‖w‖ ^ 2) =
      1 - (z / 2) * ((z - w)⁻¹ - (-z - w)⁻¹) := by
  rw [Pressure.kernel, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, hw,
    show w * w - z ^ 2 = (z - w) * (-z - w) by ring]
  field_simp
  <;> ring

/-- The first moment after squaring is the squared norm of the image of
the vector, by the adjoint identity. -/
theorem spectrum_moment (ha : IsSelfAdjoint A) (ν : Measure (spectrum ℂ A))
    (hν : ∀ f : C(spectrum ℂ A, ℂ), (∫ x, f x ∂ν) =
      ⟪e, (cfcHom (R := ℂ) ha.isStarNormal f) e⟫_ℂ) :
    (∫ x : spectrum ℂ A, ‖x.val‖ ^ 2 ∂ν) = ‖A e‖ ^ 2 := by
  let t := (ContinuousMap.id ℂ).restrict (spectrum ℂ A)
  have ht : cfcHom (R := ℂ) ha.isStarNormal t = A := cfcHom_id ha.isStarNormal
  apply Complex.ofReal_injective
  calc
    ((∫ x : spectrum ℂ A, ‖x.val‖ ^ 2 ∂ν : ℝ) : ℂ) =
        ∫ x, (star t * t) x ∂ν := by
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
        rfl
    _ = ((‖A e‖ ^ 2 : ℝ) : ℂ) := by
      rw [hν, map_mul, map_star, ht, ContinuousLinearMap.mul_apply,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]

/-- Pairing the two Cauchy kernels recovers the pressure kernel whenever
the scalar Green function is odd. -/
theorem spectrum_transform (ha : IsSelfAdjoint A) (he : ‖e‖ = 1)
    (ν : Measure (spectrum ℂ A))
    (hν : ∀ f : C(spectrum ℂ A, ℂ), (∫ x, f x ∂ν) =
      ⟪e, (cfcHom (R := ℂ) ha.isStarNormal f) e⟫_ℂ)
    (hz : z.im ≠ 0) (hodd : green A e (-z) = -green A e z) :
    1 - z * green A e z =
      ∫ x : spectrum ℂ A, Pressure.kernel z (‖x.val‖ ^ 2) ∂ν := by
  have hn : (-z).im ≠ 0 := by rw [Complex.neg_im]; exact neg_ne_zero.mpr hz
  obtain ⟨r, hr, hrA⟩ := resolvent_function ha hz
  obtain ⟨s, hs, hsA⟩ := resolvent_function ha hn
  have hpoint (x : spectrum ℂ A) :
      Pressure.kernel z (‖x.val‖ ^ 2) = (1 - (z / 2) • (r - s)) x := by
    change _ = 1 - (z / 2) * (r x - s x)
    rw [hr, hs]
    exact kernel_identity (Complex.conj_eq_iff_re.mpr (ha.mem_spectrum_eq_re x.property).symm)
      (sub_spectrum_ne ha hz x) (sub_spectrum_ne ha hn x)
  symm
  calc
    (∫ x : spectrum ℂ A, Pressure.kernel z (‖x.val‖ ^ 2) ∂ν) =
        ∫ x, (1 - (z / 2) • (r - s)) x ∂ν :=
      integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = 1 - z * green A e z := by
      rw [hν, map_sub, map_one, map_smul, map_sub, hrA, hsA,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
        inner_sub_right, inner_smul_right, inner_sub_right, inner_self_eq_norm_sq_to_K, he]
      change ((1 : ℝ) : ℂ) ^ 2 - z / 2 * (green A e z - green A e (-z)) = _
      rw [hodd, Complex.ofReal_one]
      ring

end Virial.Spectral
