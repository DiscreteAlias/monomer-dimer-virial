import Virial.RandomLogSeries

/-!
# Uniqueness of the logarithmic coefficients from the pointed recurrence

At order k, differentiating log D and multiplying back by D leaves
a triangular system. The final unknown has multiplier k because D₀ = 1.
-/

noncomputable section
open Finset
namespace Virial.RandomMatching

variable {D m : ℕ → ℝ} {j : ℕ}

theorem logAt_pointed (hD : D 0 = 1) (k : ℕ) :
    (k : ℝ) * D k = ∑ i ∈ range k, ((i : ℝ)+1) *
      (logAt (PowerSeries.mk D) (i+1) * D (k-(i+1))) := by
  cases k with
  | zero => simp
  | succ k =>
    have h := congrArg (PowerSeries.coeff k) (logAt_deriv
      (f := PowerSeries.mk D) (by rw [PowerSeries.constantCoeff_mk, hD]))
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_mk] at h
    rw [Nat.cast_succ, mul_comm, ← h]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.succ_sub_succ_eq_sub]
    ring

theorem logAt_of_pointed_through (hD : D 0 = 1) (hm : m 0 = 0)
    (h : ∀ k : ℕ, k ≤ j → (k : ℝ) * D k = ∑ i ∈ range k,
      ((i : ℝ)+1) * (m (i+1) * D (k-(i+1)))) :
    logAt (PowerSeries.mk D) j = m j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simp [logAt, hm]
    | succ j =>
      have he := (logAt_pointed hD (j+1)).symm.trans (h (j+1) le_rfl)
      have hp : (∑ i ∈ range j, ((i : ℝ)+1) *
          (logAt (PowerSeries.mk D) (i+1) * D (j+1-(i+1)))) =
          ∑ i ∈ range j, ((i : ℝ)+1) * (m (i+1) * D (j+1-(i+1))) := by
        refine sum_congr rfl fun i hi => ?_
        have hij := mem_range.mp hi
        rw [ih (i+1) (by omega) (fun k hk => h k (by omega))]
      rw [sum_range_succ, sum_range_succ, hp, add_right_inj,
        Nat.sub_self, hD, mul_one, mul_one] at he
      exact mul_left_cancel₀ (by positivity) he

theorem logAt_of_pointed (hD : D 0 = 1) (hm : m 0 = 0)
    (h : ∀ k : ℕ, (k : ℝ) * D k = ∑ i ∈ range k,
      ((i : ℝ)+1) * (m (i+1) * D (k-(i+1)))) (j : ℕ) :
    logAt (PowerSeries.mk D) j = m j :=
  logAt_of_pointed_through hD hm (fun k _ => h k)

end Virial.RandomMatching
