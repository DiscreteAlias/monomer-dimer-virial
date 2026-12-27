import Virial.RandomOccupLimit
import Virial.RandomOccupUnion
import Virial.RandomOccupWeight
import Virial.RandomMomentOps

/-!
# Moment bounds and the first absolute error of the loop coefficients
-/

noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching
open Occupancy

variable {r : ℕ}

theorem bdd_eligiblePairs (hr : 3 ≤ r) (e : ℕ) :
    Bdd (fun n (p : Pairing n r) => ((eligiblePairs p e).card : ℝ)) := by
  intro k
  let T := range (k*e+1)
  let C := (2:ℝ)^(k*e*k)
  refine ⟨C * ∑ j ∈ T, (((r:ℝ)-1)^j + 1), ?_⟩
  have hb : ∀ᶠ n in atTop, ∀ j ∈ T,
      pairAvg (fun p : Pairing n r => ((eligiblePairs p j).card : ℝ)) ≤ ((r:ℝ)-1)^j + 1 := by
    refine (eventually_all_finset _).mpr fun j _ => ?_
    obtain ⟨x,hx,h⟩ := eligiblePairs_limit hr j
    exact (h.eventually (gt_mem_nhds (by linarith : x < ((r:ℝ)-1)^j + 1))).mono
      fun _ h' => h'.le
  filter_upwards [hb] with n hn
  calc
    _ ≤ pairAvg (fun p : Pairing n r =>
        C * ∑ j ∈ T, ((eligiblePairs p j).card : ℝ)) := by
      refine pairAvg_mono fun p => ?_
      rw [Nat.abs_cast]
      unfold C T
      exact_mod_cast eligible_pow p e k
    _ ≤ _ := by
      rw [pairAvg_mul, pairAvg_sum T (fun j (p : Pairing n r) =>
        ((eligiblePairs p j).card : ℝ))]
      exact mul_le_mul_of_nonneg_left (sum_le_sum hn) (by unfold C; positivity)

theorem tiny_exceptionalPairs (hr : 3 ≤ r) (e : ℕ) :
    Tiny (fun n (p : Pairing n r) => ((exceptionalPairs p e).card : ℝ)) := by
  simpa only [Tiny,Nat.abs_cast] using exceptionalPairs_limit hr e

theorem bdd_loopCoeff (hr : 3 ≤ r) (e : ℕ) :
    Bdd (fun n (p : Pairing n r) => loopCoeff p e) := by
  apply ((bdd_const (weightBound e)).mul (bdd_eligiblePairs hr e)).mono
  exact Eventually.of_forall fun _ p => (abs_loopCoeff_le p e).trans (le_abs_self _)

theorem tiny_loopCoeff_sub (hr : 3 ≤ r) (e : ℕ) :
    Tiny (fun n (p : Pairing n r) => loopCoeff p e - (eligiblePairs p e).card) := by
  have h := (exceptionalPairs_limit hr e).const_mul (weightBound e + 1)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => pairAvg_nonneg fun _ => abs_nonneg _) ?_
  refine Eventually.of_forall fun n => ?_
  rw [← pairAvg_mul]
  exact pairAvg_mono fun p => abs_loopCoeff_sub_le p e

end Virial.RandomMatching
