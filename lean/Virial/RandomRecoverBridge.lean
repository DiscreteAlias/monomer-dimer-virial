import Virial.RandomRecoverMoments
import Virial.RandomGridLog
import Virial.RandomLoopLimit

/-!
# Combining the fixed-order estimates

A vanishing absolute error at every loop logarithm coefficient stays
negligible after substitution and passage to real logarithms.
-/

noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching

variable {r : ℕ}

theorem recover_tiny_scale (a : ℝ) {f : Obs r} (h : Tiny f) :
    Tiny (r := r) (fun n p => a * f n p) := by
  unfold Tiny at h ⊢
  simpa only [abs_mul, pairAvg_mul, mul_zero] using h.const_mul |a|

theorem recover_pull_tiny (F G : ∀ n, Pairing n r → ℕ → ℝ)
    (h : ∀ k, Tiny (r := r) (fun n p => F n p k - G n p k)) (j : ℕ) :
    Tiny (r := r) (fun n p => logPull r (F n p) j - logPull r (G n p) j) := by
  simp only [logPull, ← sum_sub_distrib, ← mul_sub]
  exact tiny_sum (range j)
    (fun i n p => ((j-1).choose i : ℝ) / (r : ℝ)^j * (F n p (i+1) - G n p (i+1)))
    (fun i _ => recover_tiny_scale _ (h (i+1)))

theorem recoversLog_of_loop (hr : 3 ≤ r) (L : ∀ n, Pairing n r → ℕ → ℝ)
    (hl : ∀ k, Tiny (r := r) (fun n p =>
      logAt (PowerSeries.mk (loopCoeff p)) k - logAt (PowerSeries.mk (occSeries r)) k -
        L n p k)) :
    RecoversLog r L := by
  intro j
  have h := recoverMean_limit hr
  have hg : PowerSeries.constantCoeff (PowerSeries.mk (occSeries r)) = 1 := by
    rw [PowerSeries.constantCoeff_mk, occSeries_zero hr]
  have hb := bdd_loopCoeff hr
  have ht₁ := tiny_pairLog_logAt (by omega : 0 < r) (bdd_pairRatio_coeff hr h hg hb) j
  have ht₂ := tiny_pairRatio_logAt hr h hg hb j
  have ht₃ := recover_pull_tiny
    (fun _ p k => logAt (PowerSeries.mk (loopCoeff p)) k -
      logAt (PowerSeries.mk (occSeries r)) k) L hl j
  change Tiny (r := r) (fun n p => coeff n (pairLog p) j - logPull r (L n p) j)
  apply ((ht₁.add ht₂).add ht₃).congr
  exact Eventually.of_forall fun n p => by ring

end Virial.RandomMatching
