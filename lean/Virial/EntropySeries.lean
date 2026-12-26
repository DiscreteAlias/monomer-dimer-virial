import Virial.Consequences
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The entropy coefficient transform

Extract coefficients from an analytic identity of functions. In particular
the correction coefficients are inputs from the Taylor expansion of the
entropy, never defined by rearranging the desired coefficient formula.
-/

noncomputable section
open FormalMultilinearSeries Filter
open scoped Topology

namespace Virial.Signs

variable {f M : ℝ → ℝ} {a m : ℕ → ℝ}

private lemma series_iff :
    HasFPowerSeriesAt f (ofScalars ℝ a) 0 ↔
      ∀ᶠ x in 𝓝 (0 : ℝ), HasSum (fun k => x ^ k * a k) (f x) := by
  simp only [hasFPowerSeriesAt_iff', sub_zero, coeff_ofScalars, smul_eq_mul]

/-- Multiplication by the variable restores the original index after
differentiation. The constant term is zero. -/
theorem euler_series (hf : HasFPowerSeriesAt f (ofScalars ℝ a) 0) :
    HasFPowerSeriesAt (fun x => x * deriv f x)
      (ofScalars ℝ (fun k => (k : ℝ) * a k)) 0 := by
  obtain ⟨r, hp⟩ := hf
  apply series_iff.mpr
  filter_upwards [hp.fderiv.eventually_hasSum] with x hx
  rw [zero_add] at hx
  have hs := hx.mapL (ContinuousLinearMap.apply ℝ ℝ x)
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, mul_zero, sub_zero]
  change HasSum (fun n => (ofScalars ℝ a).derivSeries n (fun _ => x) x)
    (fderiv ℝ f x x) at hs
  rw [fderiv_eq_smul_deriv, smul_eq_mul] at hs
  simpa only [derivSeries_apply_diag, ofScalars_apply_eq, nsmul_eq_mul, smul_eq_mul,
    mul_left_comm, mul_comm, mul_assoc] using hs

private lemma log_sum {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ => x ^ k * (1 / (k : ℝ))) (-Real.log (1-x)) := by
  apply (hasSum_nat_add_iff' 1).mp
  simpa only [Finset.sum_range_one, Nat.cast_zero, div_zero, mul_zero, sub_zero,
    Nat.cast_add, Nat.cast_one, div_eq_mul_inv, one_mul] using
      Real.hasSum_pow_div_log_of_abs_lt_one hx

private lemma linear_sum (x : ℝ) :
    HasSum (fun k : ℕ => x ^ k * (if k = 1 then (1 / 2 : ℝ) else 0)) (x / 2) := by
  have hs := hasSum_single (f := fun k : ℕ => x ^ k * (if k = 1 then (1 / 2 : ℝ) else 0))
    1 (fun k hk => by simp [hk])
  simpa [mul_one_div] using hs

/-- The elementary part contributes 1/k in degrees k ≥ 2. -/
theorem coefficient_identity_of_euler (hM : HasFPowerSeriesAt M (ofScalars ℝ m) 0)
    (hf : HasFPowerSeriesAt f (ofScalars ℝ a) 0)
    (he : ∀ᶠ x in 𝓝 (0 : ℝ),
      M x = f x - x * deriv f x - Real.log (1-x) - x / 2) :
    CoefficientIdentity m a ∧ m 0 = a 0 ∧ m 1 = 1 / 2 := by
  let c := fun k : ℕ => (a k - (k : ℝ) * a k) + 1 / (k : ℝ) -
    (if k = 1 then (1 / 2 : ℝ) else 0)
  have hc : HasFPowerSeriesAt M (ofScalars ℝ c) 0 := by
    apply series_iff.mpr
    have hb : ∀ᶠ x in 𝓝 (0 : ℝ), |x| < 1 :=
      continuousAt_id.abs.eventually (gt_mem_nhds (by simp))
    filter_upwards [series_iff.mp hf, series_iff.mp (euler_series hf), hb, he]
      with x hx hd hx1 h
    rw [h, sub_eq_add_neg (_ - _) (Real.log _)]
    simpa only [c, mul_sub, mul_add] using
      ((hx.sub hd).add (log_sum hx1)).sub (linear_sum x)
  have heq (k : ℕ) : m k = c k := by
    have hh := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ => p.coeff k)
      (hM.eq_formalMultilinearSeries hc)
    simpa only [coeff_ofScalars] using hh
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [heq]
    dsimp only [c]
    rw [if_neg (by omega)]
    ring
  · simpa [c] using heq 0
  · rw [heq]
    norm_num [c]

end Virial.Signs
