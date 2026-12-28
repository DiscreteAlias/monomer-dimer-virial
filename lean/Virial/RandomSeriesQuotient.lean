import Virial.RandomSeriesExp
import Virial.RandomLogSeries

/-!
Recover a series from a finite prefix of a difference of logarithms.
A finite Taylor polynomial gives the exponential differential identity
in each degree. No convergence of analytic power series is required.
-/

noncomputable section
open Finset
open PowerSeries (C constantCoeff derivative)

namespace Virial.RandomMatching

variable {A : ℕ → ℝ} {f g : PowerSeries ℝ} {m j : ℕ}

private def seriesTaylor (A : ℕ → ℝ) (s : ℕ) : PowerSeries ℝ :=
  ∑ i ∈ range s, C ((i.factorial : ℝ)⁻¹) * (PowerSeries.mk A)^i

private lemma coeff_seriesTaylor (ha : A 0 = 0) (hj : j < m) :
    PowerSeries.coeff j (seriesTaylor A m) = seriesExp A j := by
  simp only [seriesTaylor, map_sum, PowerSeries.coeff_C_mul, seriesExp, seriesPow,
    ← div_eq_inv_mul]
  symm
  refine sum_subset (range_mono hj) (fun i _ hi => ?_)
  obtain ⟨D, hD⟩ := PowerSeries.X_dvd_iff.mpr
    (by rw [PowerSeries.constantCoeff_mk, ha] : constantCoeff (PowerSeries.mk A) = 0)
  rw [hD, mul_pow, PowerSeries.coeff_X_pow_mul',
    if_neg (by rw [mem_range] at hi; omega), zero_div]

private lemma seriesTaylor_deriv (A : ℕ → ℝ) (s : ℕ) :
    derivative ℝ (seriesTaylor A (s+1)) =
      derivative ℝ (PowerSeries.mk A) * seriesTaylor A s := by
  have hp (i : ℕ) : derivative ℝ ((PowerSeries.mk A)^(i+1)) =
      (i+1 : PowerSeries ℝ) * (PowerSeries.mk A)^i * derivative ℝ (PowerSeries.mk A) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ (PowerSeries.mk A) (i+1), (derivative ℝ).leibniz, ih, Nat.cast_succ]
      simp only [smul_eq_mul, pow_succ]
      ring
  have ht (i : ℕ) :
      derivative ℝ (C (((i+1).factorial : ℝ)⁻¹) * (PowerSeries.mk A)^(i+1)) =
        derivative ℝ (PowerSeries.mk A) * (C ((i.factorial : ℝ)⁻¹) * (PowerSeries.mk A)^i) := by
    have hreal : (((i+1).factorial : ℝ)⁻¹) * ((i : ℝ)+1) = (i.factorial : ℝ)⁻¹ := by
      have hf : 0 < (i.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos i)
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      field_simp <;> ring
    have hc : C (((i+1).factorial : ℝ)⁻¹) * (i+1 : PowerSeries ℝ) =
        C ((i.factorial : ℝ)⁻¹) := by
      simpa only [map_mul, map_add, map_natCast, map_one] using congrArg (C (R := ℝ)) hreal
    rw [(derivative ℝ).leibniz, hp, PowerSeries.derivative_C]
    simp only [smul_eq_mul, mul_zero, add_zero, ← mul_assoc, hc]
    ring
  unfold seriesTaylor
  rw [sum_range_succ', map_add, map_sum, pow_zero, mul_one, PowerSeries.derivative_C,
    add_zero, mul_sum]
  exact sum_congr rfl fun i _ => ht i

theorem seriesExp_constantCoeff (A : ℕ → ℝ) :
    constantCoeff (PowerSeries.mk (seriesExp A)) = 1 := by
  rw [PowerSeries.constantCoeff_mk, seriesExp, sum_range_one, seriesPow, pow_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one]
  norm_num

theorem seriesExp_deriv (ha : A 0 = 0) :
    derivative ℝ (PowerSeries.mk A) * PowerSeries.mk (seriesExp A) =
      derivative ℝ (PowerSeries.mk (seriesExp A)) := by
  apply PowerSeries.ext
  intro k
  have hp : PowerSeries.coeff k (derivative ℝ (PowerSeries.mk A) * PowerSeries.mk (seriesExp A)) =
      PowerSeries.coeff k (derivative ℝ (PowerSeries.mk A) * seriesTaylor A (k+1)) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun d hd => ?_
    have h := Finset.mem_antidiagonal.mp hd
    rw [PowerSeries.coeff_mk, coeff_seriesTaylor ha (show d.2 < k+1 by omega)]
  rw [hp, ← seriesTaylor_deriv, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
    PowerSeries.coeff_mk, coeff_seriesTaylor ha (show k+1 < k+1+1 by omega)]

theorem logAt_seriesExp (ha : A 0 = 0) :
    PowerSeries.mk (logAt (PowerSeries.mk (seriesExp A))) = PowerSeries.mk A :=
  logAt_unique (seriesExp_constantCoeff A)
    (by rw [PowerSeries.constantCoeff_mk, ha]) (seriesExp_deriv ha)

/-- The coefficient of degree k+1 follows from the first k+1 log coefficients
and the already known coefficients of degrees at most k. -/
theorem coeff_eq_of_logAt_eq_through (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (hlog : ∀ i, i ≤ m → logAt f i = logAt g i) (j : ℕ) (hj : j ≤ m) :
    PowerSeries.coeff j f = PowerSeries.coeff j g := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hf, hg]
    | succ j =>
      have he : PowerSeries.coeff j (derivative ℝ f) =
          PowerSeries.coeff j (derivative ℝ g) := by
        rw [← logAt_deriv hf, ← logAt_deriv hg, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine sum_congr rfl fun d hd => ?_
        have hh := Finset.mem_antidiagonal.mp hd
        rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
          PowerSeries.coeff_mk, PowerSeries.coeff_mk, hlog (d.1+1) (by omega),
          ih d.2 (by omega) (by omega)]
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative] at he
      exact mul_right_cancel₀ (by positivity) he

/-- On a finite prefix, A = log f - log g implies f = exp(A) g. -/
theorem coeff_eq_truncConv_seriesExp_of_logAt_sub
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (hA : ∀ j, j ≤ m → A j = logAt f j - logAt g j) (j : ℕ) (hj : j ≤ m) :
    PowerSeries.coeff j f = truncConv (seriesExp A) (fun i => PowerSeries.coeff i g) j := by
  have ha : A 0 = 0 := by simpa [logAt] using hA 0 (Nat.zero_le m)
  have hprod : constantCoeff (PowerSeries.mk (seriesExp A) * g) = 1 := by
    rw [map_mul, seriesExp_constantCoeff, hg, mul_one]
  have hlog (k : ℕ) (hk : k ≤ m) :
      logAt f k = logAt (PowerSeries.mk (seriesExp A) * g) k := by
    have he := congrArg (PowerSeries.coeff k) (logAt_mul (seriesExp_constantCoeff A) hg)
    rw [logAt_seriesExp ha, map_add] at he
    simp only [PowerSeries.coeff_mk] at he
    rw [he, hA k hk, sub_add_cancel]
  rw [coeff_eq_of_logAt_eq_through hf hprod hlog j hj, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk, truncConv]

end Virial.RandomMatching
