import Virial.RandomRecoverSubst
import Virial.RandomLogEnvelope

/-!
# The inverse substitution on positive coefficients
-/

noncomputable section
open Finset
open PowerSeries (C X constantCoeff)
namespace Virial.RandomMatching

variable {r : ℕ}

theorem recoverW_step (hr : 0 < r) (j k : ℕ) :
    PowerSeries.coeff (j+1) (recoverW r ^ (k+1)) * r =
      PowerSeries.coeff j (recoverW r ^ (k+1)) + PowerSeries.coeff j (recoverW r ^ k) := by
  have h : recoverW r ^ (k+1) * (C (r : ℝ) - X) = recoverW r ^ k * X := by
    rw [pow_succ, mul_assoc, recoverW_mul hr]
  have he := congrArg (PowerSeries.coeff (j+1)) h
  rw [mul_sub, map_sub, PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X,
    PowerSeries.coeff_succ_mul_X] at he
  exact sub_eq_iff_eq_add'.mp he

theorem recoverW_coeff (hr : 0 < r) (j k : ℕ) :
    PowerSeries.coeff (j+1) (recoverW r ^ (k+1)) = (j.choose k : ℝ) / (r : ℝ)^(j+1) := by
  have hr' : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
  induction j generalizing k with
  | zero =>
    apply mul_right_cancel₀ hr'
    rw [recoverW_step hr, pow_one, div_mul_cancel₀ _ hr']
    cases k <;> simp [recoverW_zero]
  | succ j ih =>
    apply mul_right_cancel₀ hr'
    have he (x : ℝ) : (x / (r : ℝ)^(j+1+1)) * r = x / (r : ℝ)^(j+1) := by
      rw [pow_succ _ (j+1)]
      field_simp
    rw [recoverW_step hr, ih, he]
    cases k with
    | zero => simp [PowerSeries.coeff_one]
    | succ k => rw [ih, Nat.choose_succ_succ, Nat.cast_add, add_div, add_comm]

theorem recover_logPull (hr : 0 < r) (f : PowerSeries ℝ) (hf : constantCoeff f = 0)
    (j : ℕ) :
    PowerSeries.coeff j (recoverSub (recoverW_zero r) f) =
      logPull r (fun k => PowerSeries.coeff k f) j := by
  have h := recover_subst_coeff (recoverSub (recoverW_zero r))
    (by rw [recoverSub_X]; exact recoverW_zero r) f 1 j
  rw [mul_one, sum_range_succ'] at h
  simp only [recoverSub_X, mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf,
    zero_mul, add_zero] at h
  rw [h]
  cases j with
  | zero => simp [logPull]
  | succ j =>
    simp only [logPull, Nat.succ_sub_one, recoverW_coeff hr]
    exact sum_congr rfl fun _ _ => mul_comm _ _

end Virial.RandomMatching
