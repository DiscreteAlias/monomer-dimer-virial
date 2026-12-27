import Virial.RandomPairMoment
import Virial.RandomSwitch

/-!
# Square bound for uniform simple regular bipartite graphs

All levels through j=n are controlled with the same constant.
The remaining logarithmic first moment is separate.
-/

noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching

/-- The square estimate requires only the degree restriction. -/
theorem squareBound {r : ℕ} (hr : 3 ≤ r) : SquareBound r := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hq : 2 ≤ q := by omega
  refine squareBound_of_pairing (simplicity_floor (by omega)) (fun _ => pairRatio)
    (fun _ _ hp i _ => pairRatio_simple hp i) (K := 2 * Real.exp 2) (by positivity) ?_
  refine Eventually.of_forall fun n j hj hjn => ?_
  simp only [Nat.succ_sub_one, Nat.cast_succ, add_sub_cancel_right]
  exact pairing_coord_decay hq hj hjn

theorem levelMoments {r : ℕ} (hr : 3 ≤ r) : LevelMoments r :=
  (levelMoments_iff hr).mpr (squareBound hr)

theorem countsBound {r : ℕ} (hr : 3 ≤ r) : CountsBound r (51/50) :=
  counts_of_levels hr (levelMoments hr)

/-- It suffices to prove fixed-index absolute moment estimates for the logarithm. -/
theorem federbush_of_logMoments {r : ℕ} (hr : 3 ≤ r) (hl : LogMoments r (51/50)) :
    Tendsto (fun n => fraction n r (fun A => BothPositive n r (matchingCount A)))
      atTop (𝓝 1) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n => fraction n r (fun A => BothClose n r ε (matchingCount A))) atTop (𝓝 1) :=
  federbush_of_estimates hr (squareBound hr) hl

end Virial.RandomMatching
