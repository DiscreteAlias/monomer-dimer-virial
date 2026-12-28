import Virial.RandomMomentSpace

/-! Formal logarithms at constant coefficient one. Each coefficient uses
a finite Taylor polynomial. -/
noncomputable section
open Finset
open PowerSeries (C X constantCoeff derivative)
namespace Virial.RandomMatching

def logPart (f : PowerSeries ℝ) (m : ℕ) : PowerSeries ℝ :=
  ∑ i ∈ range m, C ((-1 : ℝ)^i / (i+1)) * (f-1)^(i+1)

variable {f g : PowerSeries ℝ} {j m : ℕ}

theorem logAt_part (hf : constantCoeff f = 1) (hm : j ≤ m) :
    logAt f j = PowerSeries.coeff j (logPart f m) := by
  simp only [logAt, logPart, map_sum, PowerSeries.coeff_C_mul]
  refine sum_subset (range_mono hm) fun i _ hi => ?_
  obtain ⟨d, hd⟩ := PowerSeries.X_dvd_iff.mpr
    (by rw [map_sub,hf,map_one,sub_self] : constantCoeff (f-1) = 0)
  rw [hd, mul_pow, PowerSeries.coeff_X_pow_mul', if_neg (by simp at hi; omega), mul_zero]

theorem logPart_deriv (f : PowerSeries ℝ) (m : ℕ) :
    derivative ℝ (logPart f m) * f = (1 - (1-f)^m) * derivative ℝ f := by
  have hp (i : ℕ) : derivative ℝ ((f-1)^(i+1)) =
      (i+1 : PowerSeries ℝ) * (f-1)^i * derivative ℝ f := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ (f-1) (i+1), (derivative ℝ).leibniz, ih, map_sub,
        (derivative ℝ).map_one_eq_zero, Nat.cast_succ]
      simp only [smul_eq_mul, pow_succ]
      ring
  have ht (i : ℕ) :
      derivative ℝ (C ((-1 : ℝ)^i / (i+1)) * (f-1)^(i+1)) =
        (1-f)^i * derivative ℝ f := by
    have hc : C ((-1 : ℝ)^i / (i+1)) * (i+1 : PowerSeries ℝ) = (-1)^i := by
      have he := congrArg (C (R := ℝ))
        (div_mul_cancel₀ ((-1 : ℝ)^i) (by positivity : (i : ℝ)+1 ≠ 0))
      simpa only [map_mul, map_add, map_natCast, map_one, map_pow, map_neg] using he
    rw [(derivative ℝ).leibniz, hp, PowerSeries.derivative_C]
    simp only [smul_eq_mul, mul_zero, add_zero, ← mul_assoc, hc]
    rw [← mul_pow, show -(1:PowerSeries ℝ)*(f-1) = 1-f by ring]
  induction m with
  | zero => simp [logPart]
  | succ m ih =>
    rw [show logPart f (m+1) = logPart f m +
      C ((-1 : ℝ)^m / (m+1)) * (f-1)^(m+1) by simp only [logPart, sum_range_succ],
      map_add, add_mul, ih, ht, pow_succ]
    ring

theorem logAt_deriv (hf : constantCoeff f = 1) :
    derivative ℝ (PowerSeries.mk (logAt f)) * f = derivative ℝ f := by
  apply PowerSeries.ext
  intro j
  have hh : PowerSeries.coeff j (derivative ℝ (PowerSeries.mk (logAt f)) * f) =
      PowerSeries.coeff j (derivative ℝ (logPart f (j+1)) * f) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun d hd => ?_
    have he := Finset.mem_antidiagonal.mp hd
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, PowerSeries.coeff_mk,
      logAt_part hf (show d.1+1 ≤ j+1 by omega)]
  obtain ⟨d, hd⟩ := PowerSeries.X_dvd_iff.mpr
    (by rw [map_sub, map_one, hf, sub_self] : constantCoeff (1-f) = 0)
  rw [hh, logPart_deriv, sub_mul, one_mul, map_sub, hd, mul_pow, mul_assoc,
    PowerSeries.coeff_X_pow_mul', if_neg (by omega), sub_zero]

theorem logAt_unique (hf : constantCoeff f = 1) (hg : constantCoeff g = 0)
    (he : derivative ℝ g * f = derivative ℝ f) :
    PowerSeries.mk (logAt f) = g := by
  have hn : f ≠ 0 := by intro h; simp [h] at hf
  have hh := mul_right_cancel₀ hn ((logAt_deriv hf).trans he.symm)
  apply PowerSeries.ext
  intro j
  cases j with
  | zero =>
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_zero_eq_constantCoeff_apply,hg]
    simp [logAt]
  | succ j =>
    have h := congrArg (PowerSeries.coeff j) hh
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative] at h
    exact mul_right_cancel₀ (by positivity) h

theorem logAt_mul (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    PowerSeries.mk (logAt (f*g)) = PowerSeries.mk (logAt f) + PowerSeries.mk (logAt g) := by
  refine logAt_unique (by rw [map_mul,hf,hg,one_mul]) ?_ ?_
  · simp only [map_add, PowerSeries.constantCoeff_mk, logAt, range_zero, sum_empty, zero_add]
  · rw [map_add, (derivative ℝ).leibniz]
    simp only [smul_eq_mul]
    linear_combination g * logAt_deriv hf + f * logAt_deriv hg

end Virial.RandomMatching
