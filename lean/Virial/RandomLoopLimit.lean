import Virial.RandomRecoverPair
import Virial.RandomRecoverLimit
import Virial.RandomOccupMoment

/-! The deterministic mean series from single-side occupation counts. -/
noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching

variable {r : ℕ}

theorem Tiny.avg {f : Obs r} (h : Tiny f) :
    Tendsto (fun n => pairAvg (f n)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [neg_zero] using (Tendsto.neg h)) h ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    have he := pairAvg_mono (f := fun p => -|f n p|) (g := f n) fun p => neg_abs_le _
    simpa only [pairAvg, sum_neg_distrib, neg_div] using he
  · exact Eventually.of_forall fun _ => pairAvg_mono fun _ => le_abs_self _

theorem Tiny.transfer {f g : Obs r} {x : ℝ} (h : Tiny (fun n p => f n p - g n p))
    (hg : Tendsto (fun n => pairAvg (g n)) atTop (𝓝 x)) :
    Tendsto (fun n => pairAvg (f n)) atTop (𝓝 x) := by
  simpa only [pairAvg_sub, sub_add_cancel, zero_add] using h.avg.add hg

def occSeries (r d : ℕ) : ℝ :=
  limUnder atTop (fun n : ℕ => pairAvg (fun p : Pairing n r =>
    ((eligiblePairs p d).card:ℝ)))

theorem occSeries_limit (hr : 3 ≤ r) (d : ℕ) :
    Tendsto (fun n : ℕ => pairAvg (fun p : Pairing n r =>
      ((eligiblePairs p d).card:ℝ))) atTop (𝓝 (occSeries r d)) := by
  obtain ⟨x,_,h⟩ := eligiblePairs_limit hr d
  rwa [occSeries, h.limUnder_eq]

theorem occSeries_le (hr : 3 ≤ r) (d : ℕ) :
    occSeries r d ≤ ((r:ℝ)-1)^d := by
  obtain ⟨x,hx,h⟩ := eligiblePairs_limit hr d
  rwa [occSeries, h.limUnder_eq]

theorem loop_mean_limit (hr : 3 ≤ r) (d : ℕ) :
    Tendsto (fun n : ℕ => pairAvg (fun p : Pairing n r =>
      loopCoeff p d)) atTop (𝓝 (occSeries r d)) :=
  Tiny.transfer (f := fun n (p : Pairing n r) => loopCoeff p d)
    (g := fun n (p : Pairing n r) => ((eligiblePairs p d).card:ℝ))
    (tiny_loopCoeff_sub hr d) (occSeries_limit hr d)

theorem occSeries_zero (hr : 3 ≤ r) : occSeries r 0 = 1 := by
  have h := loop_mean_limit hr 0
  simp only [loopCoeff_zero,pairAvg_const] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem recoverMean_limit (hr : 3 ≤ r) :
    RecoverLimit (fun n => recoverMean n r) (PowerSeries.mk (occSeries r)) := by
  intro k
  simp only [recoverMean_coeff hr, PowerSeries.coeff_mk]
  exact loop_mean_limit hr k

end Virial.RandomMatching
