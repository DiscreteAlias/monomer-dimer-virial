import Virial.RandomRecoverPair
import Virial.RandomRecoverLog
import Virial.RandomPointLogClean
import Virial.RandomCenter

/-! Conjugation of the recovery columns by the exact inverse substitution. -/

noncomputable section
open Finset
open PowerSeries (constantCoeff X)
namespace Virial.RandomMatching

def composedColumn (n r s j : ℕ) : ℝ :=
  PowerSeries.coeff (s+j) (recoverSub (recoverW_zero r) (recoverColumn n r s))

def composedLoops {n r : ℕ} (p : Pairing n r) : PowerSeries ℝ :=
  recoverSub (recoverW_zero r) (PowerSeries.mk (loopCoeff p))

def composedMean (r : ℕ) : PowerSeries ℝ :=
  recoverSub (recoverW_zero r) (PowerSeries.mk (occSeries r))

def cycleTarget (r : ℕ) (c : ℕ → ℝ) : ℕ → ℝ :=
  logPull r (cycleLog c (center r))

variable {n r m j : ℕ}

theorem cycleTarget_zero (r : ℕ) (c : ℕ → ℝ) : cycleTarget r c 0 = 0 := by
  simp [cycleTarget, logPull]

theorem composed_coeff (r j : ℕ) (f : PowerSeries ℝ) :
    PowerSeries.coeff j (recoverSub (recoverW_zero r) f) =
      ∑ i ∈ range (j+1), PowerSeries.coeff i f * PowerSeries.coeff j (recoverW r ^ i) := by
  simpa only [recoverSub_X, mul_one] using
    recover_subst_coeff (recoverSub (recoverW_zero r))
      (by rw [recoverSub_X]; exact recoverW_zero r) f 1 j

theorem composedColumn_zero (n r j : ℕ) :
    composedColumn n r 0 j =
      PowerSeries.coeff j (recoverSub (recoverW_zero r) (recoverMean n r)) := by
  rw [composedColumn, Nat.zero_add, recoverColumn_zero]

theorem composedColumn_vanish (n r : ℕ) {s j : ℕ} (hs : j < s) :
    PowerSeries.coeff j (recoverSub (recoverW_zero r) (recoverColumn n r s)) = 0 := by
  rw [composed_coeff]
  refine sum_eq_zero fun i hi => ?_
  have h : i < s := (mem_range_succ_iff.mp hi).trans_lt hs
  exact mul_eq_zero_of_left (recoverT_zero_of_lt n r h) _

theorem composed_triangle (hr : 3 ≤ r) (p : Pairing n r) (hj : j ≤ n) :
    PowerSeries.coeff j (composedLoops p) =
      ∑ s ∈ range (j+1), coeff n (pairRatio p) s * composedColumn n r s (j-s) := by
  have he (i : ℕ) (hi : i ≤ j) :
      loopCoeff p i = ∑ s ∈ range (j+1), coeff n (pairRatio p) s * recoverT n r s i := by
    rw [loopCoeff_triangular hr p (hi.trans hj)]
    refine sum_subset (range_mono (Nat.succ_le_succ hi)) fun s _ hs => ?_
    rw [recoverT_zero_of_lt n r (by rw [mem_range] at hs; omega : i < s), mul_zero]
  rw [composedLoops, composed_coeff]
  calc
    _ = ∑ i ∈ range (j+1), ∑ s ∈ range (j+1), coeff n (pairRatio p) s *
        recoverT n r s i * PowerSeries.coeff j (recoverW r ^ i) := by
      refine sum_congr rfl fun i hi => ?_
      rw [PowerSeries.coeff_mk, he i (mem_range_succ_iff.mp hi), sum_mul]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun s hs => ?_
      rw [composedColumn, Nat.add_sub_of_le (mem_range_succ_iff.mp hs), composed_coeff, mul_sum]
      exact sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem composedLoops_const (p : Pairing n r) : constantCoeff (composedLoops p) = 1 := by
  rw [composedLoops, recover_subst_const _ (by rw [recoverSub_X]; exact recoverW_zero r),
    PowerSeries.constantCoeff_mk, loopCoeff_zero]

theorem composedMean_const (hr : 3 ≤ r) : constantCoeff (composedMean r) = 1 := by
  rw [composedMean, recover_subst_const _ (by rw [recoverSub_X]; exact recoverW_zero r),
    PowerSeries.constantCoeff_mk, occSeries_zero hr]

theorem composed_log (hr : 0 < r) {f : PowerSeries ℝ} (hf : constantCoeff f = 1) (j : ℕ) :
    logAt (recoverSub (recoverW_zero r) f) j = logPull r (logAt f) j := by
  have h := congrArg (PowerSeries.coeff j) (recoverSub_log (recoverW_zero r) hf)
  rw [PowerSeries.coeff_mk, recover_logPull hr _ (by simp [logAt])] at h
  simpa only [PowerSeries.coeff_mk] using h

/-- Agreement of the counts on this prefix suffices. Nothing about larger
cycles, or about the logarithm beyond degree m, is required. -/
theorem clean_composed_log (hr : 3 ≤ r) {p : Pairing n r} (hc : Clean p m)
    {c : ℕ → ℝ} (ha : ∀ k, k ≤ m → c k = circuitCount p k) (hj : j ≤ m) :
    cycleTarget r c j = logAt (composedLoops p) j - logAt (composedMean r) j := by
  have hr' : 0 < r := by omega
  have hf : constantCoeff (PowerSeries.mk (loopCoeff p)) = 1 := by
    rw [PowerSeries.constantCoeff_mk, loopCoeff_zero]
  have hg : constantCoeff (PowerSeries.mk (occSeries r)) = 1 := by
    rw [PowerSeries.constantCoeff_mk, occSeries_zero hr]
  rw [composedLoops, composedMean, composed_log hr' hf, composed_log hr' hg]
  have he (k : ℕ) (hk : k ≤ m) :
      cycleLog c (center r) k = logAt (PowerSeries.mk (loopCoeff p)) k - center r k := by
    have hck : Clean p k := fun d hd => hc d (hd.trans hk)
    have hh : ∑ d ∈ range (k/2+1), cycleSign k d * c d =
        ∑ d ∈ range (k/2+1), cycleSign k d * circuitCount p d := by
      refine sum_congr rfl fun d hd => ?_
      rw [ha d (by rw [mem_range] at hd; omega)]
    rw [hck.logAt_loop, cycleLog, cycleLog, hh, ha k hk]
    ring
  rw [cycleTarget, logPull, logPull, logPull, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [he (i+1) (by rw [mem_range] at hi; omega), mul_sub]
  rfl

end Virial.RandomMatching
