import Virial.RandomRecover

/-!
# Finite coefficient rule for substitution at a series of zero constant term

The argument factors the truncation error by X^(j+1) and maps the
factorization through the algebra homomorphism.
-/

noncomputable section
open Finset
open PowerSeries (C X constantCoeff)
namespace Virial.RandomMatching

variable {a : PowerSeries ℝ} {r : ℕ}

def recoverSub (h : constantCoeff a = 0) : PowerSeries ℝ →ₐ[ℝ] PowerSeries ℝ :=
  PowerSeries.substAlgHom (R := ℝ) (PowerSeries.HasSubst.of_constantCoeff_zero' h)

theorem recoverSub_X (h : constantCoeff a = 0) : recoverSub h X = a :=
  PowerSeries.substAlgHom_X (PowerSeries.HasSubst.of_constantCoeff_zero' h)

theorem recover_map_C (σ : PowerSeries ℝ →ₐ[ℝ] PowerSeries ℝ) (x : ℝ) :
    σ (C x) = C x := σ.commutes x

theorem recover_subst_coeff (σ : PowerSeries ℝ →ₐ[ℝ] PowerSeries ℝ)
    (hσ : constantCoeff (σ X) = 0) (f g : PowerSeries ℝ) (j : ℕ) :
    PowerSeries.coeff j (σ f * g) =
      ∑ i ∈ range (j+1), PowerSeries.coeff i f * PowerSeries.coeff j (σ X ^ i * g) := by
  let F := ∑ i ∈ range (j+1), C (PowerSeries.coeff i f) * X ^ i
  have hd : X ^ (j+1) ∣ f - F := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro i hi
    have him := mem_range.mpr hi
    rw [map_sub, sub_eq_zero]
    simp only [F, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    simp [mul_ite, him]
  obtain ⟨d, hd⟩ := hd
  obtain ⟨b, hb⟩ := PowerSeries.X_dvd_iff.mpr hσ
  have he := congrArg σ hd
  rw [map_sub, map_mul, map_pow, hb, mul_pow] at he
  have hv : X ^ (j+1) ∣ σ f * g - σ F * g := by
    rw [← sub_mul, he]
    exact ⟨b^(j+1) * σ d * g, by ring⟩
  have hc := PowerSeries.X_pow_dvd_iff.mp hv j (Nat.lt_succ_self j)
  rw [map_sub, sub_eq_zero] at hc
  rw [hc]
  simp only [F, map_sum, sum_mul, map_mul, map_pow, recover_map_C, mul_assoc,
    PowerSeries.coeff_C_mul]

theorem recover_subst_id (σ : PowerSeries ℝ →ₐ[ℝ] PowerSeries ℝ)
    (hσ : σ X = X) (f : PowerSeries ℝ) : σ f = f := by
  apply PowerSeries.ext
  intro j
  have h := recover_subst_coeff σ (by rw [hσ]; simp) f 1 j
  simp only [mul_one, hσ, PowerSeries.coeff_X_pow] at h
  simpa [mul_ite] using h

theorem recover_subst_const (σ : PowerSeries ℝ →ₐ[ℝ] PowerSeries ℝ)
    (hσ : constantCoeff (σ X) = 0) (f : PowerSeries ℝ) :
    constantCoeff (σ f) = constantCoeff f := by
  simpa using recover_subst_coeff σ hσ f 1 0

def recoverW (r : ℕ) : PowerSeries ℝ := X * (C (r : ℝ) - X)⁻¹

theorem recoverW_zero (r : ℕ) : constantCoeff (recoverW r) = 0 := by simp [recoverW]

theorem recoverP_zero (r : ℕ) : constantCoeff (recoverP r) = 0 := by simp [recoverP]

theorem recoverW_mul (hr : 0 < r) : recoverW r * (C (r : ℝ) - X) = X := by
  have hr' : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
  rw [recoverW, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [hr']), mul_one]

theorem recoverP_mul (r : ℕ) : recoverP r * (1 + X) = C (r : ℝ) * X := by
  rw [recoverP, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), mul_one]

theorem recoverPW (hr : 0 < r) : recoverSub (recoverP_zero r) (recoverW r) = X := by
  have hn : C (r : ℝ) - recoverP r ≠ 0 := by
    intro h
    have he := congrArg constantCoeff h
    rw [map_sub, PowerSeries.constantCoeff_C, recoverP_zero, sub_zero, map_zero] at he
    exact (Nat.cast_pos.mpr hr).ne' he
  have h := congrArg (recoverSub (recoverP_zero r)) (recoverW_mul hr)
  rw [map_mul, map_sub, recover_map_C, recoverSub_X] at h
  apply mul_right_cancel₀ hn
  linear_combination h + recoverP_mul r

theorem recoverPW_apply (hr : 0 < r) (f : PowerSeries ℝ) :
    recoverSub (recoverP_zero r) (recoverSub (recoverW_zero r) f) = f := by
  apply recover_subst_id ((recoverSub (recoverP_zero r)).comp (recoverSub (recoverW_zero r)))
  rw [AlgHom.comp_apply, recoverSub_X, recoverPW hr]

end Virial.RandomMatching
