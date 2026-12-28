import Virial.RandomCircuitVariance
import Virial.RandomRecoverBridge
import Virial.RandomPointLogClean

/-!
# Simultaneous graph and virial positivity

For every fixed r ≥ 3 the uniform simple bipartite model with two
specified labelled sides satisfies both sets of inequalities with
probability tending to one. The stronger relative-error assertion
includes orders growing with n and the perfect-matching boundary.
-/

noncomputable section
open Filter Topology Finset
namespace Virial.RandomMatching

variable {r : ℕ}

theorem cycleLog_bdd (hr : 3 ≤ r) (k : ℕ) :
    Bdd (fun n (p : Pairing n r) => cycleLog (circuitCount p) (center r) k) := by
  exact ((bdd_circuit hr k).sub (bdd_const _)).add
    (bdd_sum (range (k/2+1))
      (fun d _ p => cycleSign k d * circuitCount p d)
      (fun d _ => (bdd_const _).mul (bdd_circuit hr d)))

theorem loopLog_bdd (hr : 3 ≤ r) (k : ℕ) :
    Bdd (fun n (p : Pairing n r) => logAt (PowerSeries.mk (loopCoeff p)) k) := by
  let F : RecoverObs r := fun _ p => PowerSeries.mk (loopCoeff p)
  have hF : RecoverSeriesClose F F := by
    intro j
    simp only [F,PowerSeries.coeff_mk]
    exact Grid.close_refl (bdd_loopCoeff hr j)
  exact (hF.logAt k).left

theorem recoversLog (hr : 3 ≤ r) :
    RecoversLog r (fun _ p => cycleLog (circuitCount p) (center r)) := by
  apply recoversLog_of_loop hr
  intro k
  apply tiny_of_clean hr k (((loopLog_bdd hr k).sub (bdd_const _)).sub (cycleLog_bdd hr k))
  intro n p hp
  rw [hp.logAt_loop]
  unfold cycleLog center
  ring

theorem pairLogBound (hr : 3 ≤ r) : PairLogBound r := by
  apply pairLogBound_of_recovery hr _ (recoversLog hr)
  intro k hk
  have hp (d : ℕ) : 0 < ((r:ℝ)-1)^d :=
    pow_pos (by exact sub_pos.mpr (by exact_mod_cast (by omega : 1 < r))) _
  have hm : ∀ᶠ n in atTop, ∀ d ∈ range (k/2+1),
      pairAvg (fun p : Pairing n r => |circuitCount p d|) ≤ 2 * ((r:ℝ)-1)^d := by
    refine (eventually_all_finset _).mpr fun d _ => ?_
    have he := (cMean_limit hr d).eventually (gt_mem_nhds
      (by linarith [hp d, center_le hr d] : center r d < 2 * ((r:ℝ)-1)^d))
    filter_upwards [he] with n hn
    simp only [abs_of_nonneg (circuitCount_nonneg _ _)]
    exact hn.le
  have hv := (circuit_variance_limit hr k).eventually (gt_mem_nhds
    (by linarith [hp k, center_le hr k] : center r k < 4 * ((r:ℝ)-1)^k))
  filter_upwards [hm,hv] with n hn h
  exact cycleLog_majorant hr hk (fun p => circuitCount p) (center r) h.le hn

theorem logMoments (hr : 3 ≤ r) : LogMoments r (51/50) :=
  logMoments_of_pairing hr (pairLogBound hr)

/-- Joint all-orders signs and convergence of the largest relative errors. -/
theorem federbush (hr : 3 ≤ r) :
    Tendsto (fun n => fraction n r (fun A => BothPositive n r (matchingCount A)))
      atTop (𝓝 1) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n => fraction n r (fun A => BothClose n r ε (matchingCount A))) atTop (𝓝 1) :=
  federbush_of_logMoments hr (logMoments hr)

end Virial.RandomMatching
