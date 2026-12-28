import Virial.RandomRecover
import Virial.RandomLoopIdentity
import Virial.RandomLoopMean

/-!
# The recovery matrix on uniform stub bijections
-/

noncomputable section
open Finset
namespace Virial.RandomMatching

variable {n r k : ℕ}

theorem loopCoeff_triangular (hr : 3 ≤ r) (p : Pairing n r) (hk : k ≤ n) :
    loopCoeff p k = ∑ s ∈ range (k+1), coeff n (pairRatio p) s * recoverT n r s k :=
  recover_pair (by omega) p hk (loop_identity hr p)

theorem loopCoeff_expansion (hr : 3 ≤ r) (p : Pairing n r) (k : ℕ) :
    loopCoeff p k = ∑ i ∈ range (n+1), (stubCount p i : ℝ) *
      PowerSeries.coeff k (loopA n r * loopT r ^ i) := by
  have h := recoverSeries_coeff n r k (fun i => (stubCount p i : ℝ))
  rw [recoverSeries_eq, ← loop_identity hr p, PowerSeries.coeff_mk] at h
  exact h

theorem recoverMean_coeff (hr : 3 ≤ r) (n k : ℕ) :
    PowerSeries.coeff k (recoverMean n r) =
      pairAvg (fun p : Pairing n r => loopCoeff p k) := by
  rw [recoverMean, recoverSeries_coeff]
  simp only [loopCoeff_expansion hr, pairAvg_sum]
  refine sum_congr rfl fun i hi => ?_
  have h := pairAvg_stubCount hr (mem_range_succ_iff.mp hi)
  rw [pairAvg] at h
  rw [pairAvg, ← sum_mul, mul_div_right_comm, h]

end Virial.RandomMatching
