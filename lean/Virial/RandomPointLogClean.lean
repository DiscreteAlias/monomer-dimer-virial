import Virial.RandomPointLogCycle
import Virial.RandomPointTotal
import Virial.RandomOccupWeight

/-! Specialization of the finite recurrences to an individual pairing. -/
noncomputable section
open Finset
namespace Virial.RandomMatching

variable {n r j : ℕ} {p : Pairing n r}

theorem Clean.logAt_loop (h : Clean p j) :
    logAt (PowerSeries.mk (loopCoeff p)) j = cycleLog (circuitCount p) (fun _ => 0) j := by
  have hc (k : ℕ) (hk : k ≤ j) : Clean p k := fun e he => h e (he.trans hk)
  have hw (k : ℕ) (hk : k ≤ j) : loopCoeff p k = (eligiblePairs p k).card := by
    have ht := abs_loopCoeff_sub_le p k
    rw [h k hk, card_empty, Nat.cast_zero, mul_zero] at ht
    exact sub_eq_zero.mp (abs_nonpos_iff.mp ht)
  have hz : circuitCount p 0 = 0 := by
    have he : circuits p 0 = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun s hs => ?_
      obtain ⟨hs,ht⟩ := mem_circuits.mp hs
      exact (card_pos.mpr ht.2.1).ne' hs
    rw [circuitCount, he, card_empty, Nat.cast_zero]
  refine logAt_of_circuit_pointing
    (a := fun d t => apart (circuits p d) (eligiblePairs p t)) (loopCoeff_zero p) hz ?_ ?_
  · intro k hk
    rw [hw k hk]
    exact pointed_total (hc k hk)
  · intro d t hd ht
    rw [hw t (by omega)]
    exact pointed_split (hc (d+t) ht) hd

end Virial.RandomMatching
