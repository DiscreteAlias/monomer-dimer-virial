import Virial.RandomRecoverClose
import Virial.RandomRecoverLog

/-!
# Transfer of fixed moments from loops to Newton coefficients

Both the actual Newton coefficients and their limiting inverse
approximations are polynomials in a common finite list of loop coefficients.
The approximation error tends to zero in absolute mean through the logarithm.
-/

noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching

variable {r : ℕ} {g : PowerSeries ℝ}

theorem recover_pair_close (hr : 3 ≤ r) (h : RecoverLimit (fun n => recoverMean n r) g)
    (hg : PowerSeries.constantCoeff g = 1)
    (hb : ∀ k, Bdd (r := r) (fun _ p => loopCoeff p k)) :
    RecoverSeriesClose (r := r)
      (fun n p => PowerSeries.mk (coeff n (pairRatio p)))
      (fun _ p => recoverOutput r g (PowerSeries.mk (loopCoeff p))) := by
  intro j
  have he := Grid.close_sum (range (j+1))
    (fun i n (p : Pairing n r) => loopCoeff p i * recoverInv (recoverT n r) j i)
    (fun i n (p : Pairing n r) => loopCoeff p i * recoverInv (recoverMatrix r g) j i)
    (fun i _ => (Grid.close_refl (hb i)).mul
      (Grid.close_tendsto (recover_inverse_limit hr h hg j i)))
  refine he.congr ?_ ?_
  · filter_upwards [eventually_ge_atTop j] with n hn
    intro p
    rw [PowerSeries.coeff_mk, recover_pair_coeff hr hn p]
  · refine Eventually.of_forall fun n p => ?_
    rw [recoverOutput_coeff (by omega : 0 < r) hg]
    simp only [PowerSeries.coeff_mk]

theorem bdd_pairRatio_coeff (hr : 3 ≤ r) (h : RecoverLimit (fun n => recoverMean n r) g)
    (hg : PowerSeries.constantCoeff g = 1)
    (hb : ∀ k, Bdd (r := r) (fun _ p => loopCoeff p k)) (j : ℕ) :
    Bdd (r := r) (fun n p => coeff n (pairRatio p) j) := by
  simpa only [PowerSeries.coeff_mk] using (recover_pair_close hr h hg hb j).left

theorem tiny_pairRatio_logAt (hr : 3 ≤ r) (h : RecoverLimit (fun n => recoverMean n r) g)
    (hg : PowerSeries.constantCoeff g = 1)
    (hb : ∀ k, Bdd (r := r) (fun _ p => loopCoeff p k)) (j : ℕ) :
    Tiny (r := r) (fun n p =>
      logAt (PowerSeries.mk (coeff n (pairRatio p))) j -
        logPull r (fun k => logAt (PowerSeries.mk (loopCoeff p)) k - logAt g k) j) := by
  apply ((recover_pair_close hr h hg hb).logAt j).tiny.congr
  refine Eventually.of_forall fun n p => ?_
  have hf : PowerSeries.constantCoeff (PowerSeries.mk (loopCoeff p)) = 1 := by
    rw [PowerSeries.constantCoeff_mk, loopCoeff_zero]
  rw [recoverOutput_logAt (by omega : 0 < r) hf hg]

end Virial.RandomMatching
