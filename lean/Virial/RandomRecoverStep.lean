import Virial.RandomRecoverDiff

/-!
# Triangular recurrence for transformed mean columns
-/

noncomputable section
open Finset
open PowerSeries (C X)
namespace Virial.RandomMatching

variable {n r s : ℕ}

theorem recover_basis_step (hs : s < n) (i : ℕ) :
    ((n : ℝ) - s) * B n (s+1) i = ((i : ℝ) - s) * B n s i := by
  have ha : (n.choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hs.le)
  have hb : (n.choose (s+1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hs)
  rw [B, B, ← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff hb ha]
  linear_combination (i.choose (s+1) : ℝ) * -(choose_step_real n s)
    + (n.choose (s+1) : ℝ) * choose_step_real i s

theorem recoverColumn_step (hr : 3 ≤ r) (hs : s < n) :
    C ((n : ℝ) - s) * (recoverColumn n r (s+1) - recoverP r * recoverColumn n r s) =
      recoverD r (recoverColumn n r s) +
        C (s : ℝ) * ((recoverP r - 1) * recoverColumn n r s) := by
  simp only [recoverColumn, recoverSeries, recoverD_sum, mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [recoverD_mul, recoverD_C, recoverD_term n i hr]
  have h := congrArg (C : ℝ →+* PowerSeries ℝ) (recover_basis_step hs i)
  simp only [map_mul, map_sub, map_natCast] at h ⊢
  linear_combination C (pairingMean n r i) * (loopA n r * loopT r ^ i) * h

theorem recoverT_step (hr : 3 ≤ r) (hs : s < n) (k : ℕ) :
    recoverT n r (s+1) k =
      PowerSeries.coeff k (recoverP r * recoverColumn n r s) +
      (PowerSeries.coeff k (recoverD r (recoverColumn n r s)) +
        s * PowerSeries.coeff k ((recoverP r - 1) * recoverColumn n r s)) / ((n : ℝ) - s) := by
  have h := congrArg (PowerSeries.coeff k) (recoverColumn_step hr hs)
  rw [PowerSeries.coeff_C_mul, map_sub, map_add, PowerSeries.coeff_C_mul] at h
  have hn : (n : ℝ) - s ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hs)).ne'
  rw [recoverT, ← sub_eq_iff_eq_add', eq_div_iff hn, mul_comm]
  exact h

end Virial.RandomMatching
