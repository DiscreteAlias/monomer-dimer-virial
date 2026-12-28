import Virial.RandomCircuitVariance

/-!
# Mixed moments of two fixed circuit counts

For different lengths an intersection forces a defective union. The
disjoint part has asymptotically factorized mean. At equal lengths the
diagonal contributes one extra circuit mean.
-/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching

theorem circuit_product_clean {n r i k : ℕ} {p : Pairing n r}
    (hik : i ≠ k) (h : Clean p (i+k)) :
    circuitCount p i * circuitCount p k = apart (circuits p i) (circuits p k) := by
  have he : Point.meeting (circuits p i) (circuits p k) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun v hv => ?_
    obtain ⟨hs,ht,hd⟩ := Point.mem_meeting.mp hv
    obtain ⟨hi,hs⟩ := mem_circuits.mp hs
    obtain ⟨hk,ht⟩ := mem_circuits.mp ht
    have heq := h.circuit_eq hs ht ((card_union_le _ _).trans_eq (by rw [hi,hk])) hd
    exact hik ((hi.symm.trans (congrArg card heq)).trans hk)
  rw [circuitCount,circuitCount,Point.product,he,card_empty,Nat.cast_zero,add_zero]

theorem circuit_cross_limit {r : ℕ} (hr : 3 ≤ r) (i k : ℕ) :
    Tendsto (fun n => pairAvg (fun p : Pairing n r => circuitCount p i * circuitCount p k))
      atTop (𝓝 ((if i = k then center r i else 0) + center r i * center r k)) := by
  by_cases hik : i = k
  · subst k
    simpa only [if_pos rfl,sq] using circuit_square_limit hr i
  rw [if_neg hik,zero_add,mul_comm (center r i)]
  have hx : Bdd (fun n (p : Pairing n r) => apart (circuits p i) (circuits p k)) :=
    bdd_apart (a := i) (b := k) hr (fun _ p => circuits p i) (fun _ p => circuits p k)
      (fun _ p => circuits_sub p i) (fun _ p => circuits_sub p k)
  have he := tiny_of_clean hr (i+k) (((bdd_circuit hr i).mul (bdd_circuit hr k)).sub hx)
    (fun _ _ h => sub_eq_zero.mpr (circuit_product_clean hik h))
  have ha : Tendsto (fun n => pairAvg (fun p : Pairing n r =>
      apart (circuits p i) (circuits p k)) - cMean n r k * cMean n r i) atTop (𝓝 0) :=
    apart_error (a := i) (b := k) hr (fun _ p => circuits p i) (fun _ p => circuits p k)
      (fun n => local_circuit n r i) (fun n => local_circuit n r k)
      (fun _ p => circuits_sub p i) (fun _ p => circuits_sub p k)
  have ht := he.avg.add (ha.add ((cMean_limit hr k).mul (cMean_limit hr i)))
  simpa only [pairAvg_sub, sub_add_cancel, zero_add] using ht

end Virial.RandomMatching
