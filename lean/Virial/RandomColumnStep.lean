import Virial.RandomColumnIdentity
import Virial.RandomColumnBound
import Virial.RandomRecoverStep

/-!
# Recovery after the substitution w = z / (r-z)

Differentiate the finite coefficient formula for substitution. This proves
the formal chain rule without analytic convergence assumptions. Conjugating
the Euler operator and removing the power z^s then gives ColumnStep.
-/

noncomputable section
open Finset
open PowerSeries (C X constantCoeff derivative)
namespace Virial.RandomMatching

variable {n r s m : ℕ}

def columnJSeries (r : ℕ) : PowerSeries ℝ :=
  -(C (r : ℝ)-1) * (1-X) * (C (r : ℝ) + (C (r : ℝ)-2)*X)⁻¹

def columnHSeries (r : ℕ) : PowerSeries ℝ := 1-X + X*columnJSeries r

def columnJ (r j : ℕ) : ℝ := PowerSeries.coeff j (columnJSeries r)
def columnH (r j : ℕ) : ℝ := PowerSeries.coeff j (columnHSeries r)

private theorem column_deriv_coeff (f : PowerSeries ℝ) (j : ℕ) :
    PowerSeries.coeff j (derivative ℝ f) =
      PowerSeries.coeff (j+1) f * ((j : ℝ)+1) := by
  simp only [PowerSeries.coeff_derivative, Nat.cast_succ] <;> ring

private theorem column_deriv_pow (f : PowerSeries ℝ) (i : ℕ) :
    derivative ℝ (f^(i+1)) = C ((i : ℝ)+1) * (f^i * derivative ℝ f) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ f (i+1), (derivative ℝ).leibniz, ih]
    simp only [smul_eq_mul, Nat.cast_succ, map_add, map_one, pow_succ]
    ring

theorem composed_derivative (r : ℕ) (f : PowerSeries ℝ) :
    derivative ℝ (recoverSub (recoverW_zero r) f) =
      recoverSub (recoverW_zero r) (derivative ℝ f) * derivative ℝ (recoverW r) := by
  apply PowerSeries.ext
  intro j
  have he := recover_subst_coeff (recoverSub (recoverW_zero r))
    (by rw [recoverSub_X]; exact recoverW_zero r) (derivative ℝ f) (derivative ℝ (recoverW r)) j
  have hz : PowerSeries.coeff (j+1) (recoverW r ^ 0) = 0 := by simp [PowerSeries.coeff_one]
  rw [column_deriv_coeff, composed_coeff, sum_range_succ', hz, mul_zero, add_zero, sum_mul, he]
  refine sum_congr rfl fun i _ => ?_
  have hp := congrArg (PowerSeries.coeff j) (column_deriv_pow (recoverW r) i)
  rw [column_deriv_coeff, PowerSeries.coeff_C_mul] at hp
  rw [column_deriv_coeff, recoverSub_X]
  linear_combination PowerSeries.coeff (i+1) f * hp

theorem columnJ_relation (hr : 0 < r) :
    (C (r : ℝ) + (C (r : ℝ)-2)*X) * columnJSeries r = -(C (r : ℝ)-1) * (1-X) := by
  have hu : constantCoeff (C (r : ℝ) + (C (r : ℝ)-2)*X) ≠ 0 := by
    simpa using (Nat.cast_pos.mpr hr : (0 : ℝ) < r).ne'
  rw [columnJSeries, mul_comm (C (r : ℝ) + (C (r : ℝ)-2)*X),
    mul_assoc (-(C (r : ℝ)-1) * (1-X)), PowerSeries.inv_mul_cancel _ hu, mul_one]

private theorem columnH_relation (hr : 0 < r) :
    columnHSeries r * (1 + (C (r : ℝ)-1) * recoverW r) = 1-X := by
  have hw := recoverW_mul hr
  have h1 : columnHSeries r * (C (r : ℝ) + (C (r : ℝ)-2)*X) =
      (1-X)*(C (r : ℝ)-X) := by
    rw [columnHSeries]
    linear_combination X * columnJ_relation hr
  have h2 : (C (r : ℝ) + (C (r : ℝ)-2)*X)*(1+recoverW r) =
      C (r : ℝ) * (1+(C (r : ℝ)-1)*recoverW r) := by
    linear_combination -(C (r : ℝ)-2) * hw
  have h3 : (C (r : ℝ)-X)*(1+recoverW r) = C (r : ℝ) := by
    linear_combination hw
  have hc : C (r : ℝ) ≠ 0 := by
    intro h
    have he := congrArg constantCoeff h
    rw [PowerSeries.constantCoeff_C, map_zero] at he
    exact (Nat.cast_pos.mpr hr : (0 : ℝ) < r).ne' he
  apply mul_left_cancel₀ hc
  linear_combination (1+recoverW r)*h1 - columnHSeries r*h2 + (1-X)*h3

private theorem column_slope (hr : 0 < r) :
    X * columnHSeries r * derivative ℝ (recoverW r) * (1+(C (r : ℝ)-1)*recoverW r) =
      recoverW r * (1-(C (r : ℝ)-1)*recoverW r) := by
  have hw := recoverW_mul hr
  have hd := congrArg (derivative ℝ) hw
  rw [(derivative ℝ).leibniz, map_sub (derivative ℝ), PowerSeries.derivative_C,
    PowerSeries.derivative_X] at hd
  simp only [smul_eq_mul] at hd
  have hd' : X * derivative ℝ (recoverW r) = recoverW r * (1+recoverW r) := by
    linear_combination recoverW r * hd - derivative ℝ (recoverW r) * hw
  have he : (1-X)*(1+recoverW r) = 1-(C (r : ℝ)-1)*recoverW r := by
    linear_combination hw
  calc
    _ = X * derivative ℝ (recoverW r) *
        (columnHSeries r * (1+(C (r : ℝ)-1)*recoverW r)) := by ring
    _ = recoverW r * ((1-X)*(1+recoverW r)) := by rw [hd', columnH_relation hr]; ring
    _ = _ := by rw [he]

private theorem composed_recoverD (hr : 0 < r) (f : PowerSeries ℝ) :
    recoverSub (recoverW_zero r) (recoverD r f) =
      X * columnHSeries r * derivative ℝ (recoverSub (recoverW_zero r) f) := by
  have hf : recoverD r f * (1+C ((r : ℝ)-1)*X) =
      X * (1-C ((r : ℝ)-1)*X) * derivative ℝ f := by
    have hu := PowerSeries.inv_mul_cancel (1+C ((r : ℝ)-1)*X) (by simp)
    rw [recoverD]
    linear_combination X * (1-C ((r : ℝ)-1)*X) * derivative ℝ f * hu
  have he := congrArg (recoverSub (recoverW_zero r)) hf
  simp only [map_mul, map_add, map_sub, map_one, recoverSub_X, recover_map_C] at he
  have hq : 1+(C (r : ℝ)-1)*recoverW r ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    simp [recoverW_zero] at hc
  apply mul_right_cancel₀ hq
  rw [he, composed_derivative]
  linear_combination -(recoverSub (recoverW_zero r) (derivative ℝ f)) * column_slope hr

private theorem composed_recoverP (hr : 0 < r) :
    recoverSub (recoverW_zero r) (recoverP r) = X := by
  have hu : 1+recoverW r ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    simp [recoverW_zero] at hc
  have he := congrArg (recoverSub (recoverW_zero r)) (recoverP_mul r)
  simp only [map_mul, map_add, map_one, recoverSub_X, recover_map_C] at he
  apply mul_right_cancel₀ hu
  linear_combination he + recoverW_mul hr

private theorem composed_factor (n r s : ℕ) :
    recoverSub (recoverW_zero r) (recoverColumn n r s) =
      X^s * PowerSeries.mk (composedColumn n r s) := by
  apply PowerSeries.ext
  intro j
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hs : s ≤ j
  · rw [if_pos hs, PowerSeries.coeff_mk, composedColumn, Nat.add_sub_of_le hs]
  · rw [if_neg hs]
    exact composedColumn_vanish n r (by omega)

private theorem column_factor_step (r s : ℕ) (U : PowerSeries ℝ) :
    X * columnHSeries r * derivative ℝ (X^s * U) + C (s : ℝ) * ((X-1) * (X^s * U)) =
      X^(s+1) * (columnHSeries r * derivative ℝ U + C (s : ℝ) * (columnJSeries r * U)) := by
  have hd : X * derivative ℝ ((X : PowerSeries ℝ)^s) = C (s : ℝ) * X^s := by
    cases s with
    | zero => simp
    | succ t =>
      rw [column_deriv_pow X t, PowerSeries.derivative_X, Nat.cast_succ, pow_succ]
      ring
  rw [(derivative ℝ).leibniz, pow_succ, columnHSeries]
  simp only [smul_eq_mul]
  linear_combination (1-X + X*columnJSeries r) * U * hd

private theorem composed_step_series (hr : 3 ≤ r) (hs : s < n) :
    C ((n : ℝ)-s) * (PowerSeries.mk (composedColumn n r (s+1)) -
      PowerSeries.mk (composedColumn n r s)) =
    columnHSeries r * derivative ℝ (PowerSeries.mk (composedColumn n r s)) +
      C (s : ℝ) * (columnJSeries r * PowerSeries.mk (composedColumn n r s)) := by
  have hr' : 0 < r := by omega
  have he := congrArg (recoverSub (recoverW_zero r)) (recoverColumn_step hr hs)
  simp only [map_sub (recoverSub (recoverW_zero r)), map_add (recoverSub (recoverW_zero r)),
    map_mul (recoverSub (recoverW_zero r)), map_one (recoverSub (recoverW_zero r)),
    recover_map_C, composed_recoverP hr', composed_recoverD hr', composed_factor] at he
  rw [column_factor_step] at he
  have hx : (X : PowerSeries ℝ) ≠ 0 := by
    intro h
    have h1 := congrArg (PowerSeries.coeff 1) h
    simp at h1
  apply mul_left_cancel₀ (pow_ne_zero (s+1) hx)
  rw [pow_succ] at he ⊢
  linear_combination he

private theorem column_coeff_conv (f g : PowerSeries ℝ) (j : ℕ) :
    PowerSeries.coeff j (f*g) = truncConv (fun k => PowerSeries.coeff k f)
      (fun k => PowerSeries.coeff k g) j := by
  rw [truncConv, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- The actual recovered columns obey the recurrence in the perturbation bound. -/
theorem composedColumn_step (hr : 3 ≤ r) (hm : m ≤ n) :
    ColumnStep n m (columnH r) (columnJ r) (composedColumn n r) := by
  intro s hs j _
  have hsn := hs.trans_le hm
  have he := congrArg (PowerSeries.coeff j) (composed_step_series hr hsn)
  have hd (k : ℕ) : PowerSeries.coeff k (derivative ℝ (PowerSeries.mk (composedColumn n r s))) =
      columnDeriv (composedColumn n r s) k := by
    rw [column_deriv_coeff, PowerSeries.coeff_mk, columnDeriv, mul_comm]
  rw [PowerSeries.coeff_C_mul, map_sub, map_add, PowerSeries.coeff_C_mul,
    column_coeff_conv, column_coeff_conv] at he
  simp only [hd, PowerSeries.coeff_mk] at he
  have hn : (n : ℝ)-s ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hsn : (s : ℝ) < n)).ne'
  rw [← sub_eq_iff_eq_add', eq_div_iff hn, mul_comm]
  exact he

end Virial.RandomMatching
