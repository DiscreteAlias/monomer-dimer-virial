import Virial.RandomPoint
import Virial.RandomLoopLimit
import Virial.RandomMark

/-!
# Passing identities through the exceptional event

For every fixed cutoff the indicator of a non-cycle union has vanishing
first moment. Multiplication by a count with bounded moments preserves
this property.
-/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching

variable {n r : ℕ}

theorem bdd_circuit (hr : 3 ≤ r) (d : ℕ) :
    Bdd (fun n (p : Pairing n r) => circuitCount p d) := by
  apply (bdd_eligiblePairs hr d).mono
  refine Eventually.of_forall fun _ p => ?_
  rw [abs_of_nonneg (circuitCount_nonneg p d), Nat.abs_cast]
  exact circuitCount_le p d

theorem apart_le (F G : Finset (EdgeSet n r)) :
    apart F G ≤ (F.card : ℝ) * G.card := by
  unfold apart
  rw [← Nat.cast_mul, ← card_product]
  exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))

theorem bdd_apart {a b : ℕ} (hr : 3 ≤ r)
    (F G : ∀ n, Pairing n r → Finset (EdgeSet n r))
    (hf : ∀ n p, F n p ⊆ eligiblePairs p a)
    (hg : ∀ n p, G n p ⊆ eligiblePairs p b) :
    Bdd (fun n p => apart (F n p) (G n p)) := by
  apply ((bdd_eligiblePairs hr a).mul (bdd_eligiblePairs hr b)).mono
  refine Eventually.of_forall fun n p => ?_
  rw [abs_of_nonneg (by unfold apart; positivity : 0 ≤ apart (F n p) (G n p)),
    abs_mul, Nat.abs_cast, Nat.abs_cast]
  exact (apart_le _ _).trans (mul_le_mul (Nat.cast_le.mpr (card_le_card (hf n p)))
    (Nat.cast_le.mpr (card_le_card (hg n p))) (by positivity) (by positivity))

theorem tiny_unclean (hr : 3 ≤ r) (m : ℕ) :
    Tiny (fun n (p : Pairing n r) => mark (¬Clean p m)) := by
  apply (tiny_sum (range (m+1))
    (fun d n (p : Pairing n r) => ((exceptionalPairs p d).card:ℝ))
    (fun d _ => tiny_exceptionalPairs hr d)).mono
  refine Eventually.of_forall fun n p => ?_
  rw [abs_of_nonneg (mark_nonneg _)]
  by_cases h : Clean p m
  · simp only [mark_of_false (not_not.mpr h)]
    exact abs_nonneg _
  unfold Clean at h
  push Not at h
  obtain ⟨d,hd,hne⟩ := h
  refine (mark_le_one _).trans (le_trans ?_ (le_abs_self _))
  have hx : (1:ℝ) ≤ (exceptionalPairs p d).card := by
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
  exact hx.trans (single_le_sum (f := fun e => ((exceptionalPairs p e).card:ℝ))
    (fun _ _ => by positivity) (mem_range_succ_iff.mpr hd))

theorem tiny_of_clean {f : Obs r} (hr : 3 ≤ r) (m : ℕ) (hf : Bdd f)
    (hz : ∀ n p, Clean p m → f n p = 0) : Tiny f := by
  have hu : Bdd (fun n (p : Pairing n r) => mark (¬ Clean p m)) := by
    apply (bdd_const 1).mono
    refine Eventually.of_forall fun n p => ?_
    rw [abs_of_nonneg (mark_nonneg _), abs_one]
    exact mark_le_one _
  apply ((tiny_unclean hr m).mul hu hf).congr
  refine Eventually.of_forall fun n p => ?_
  by_cases h : Clean p m
  · rw [hz n p h, mul_zero]
  · rw [mark_of_true h, one_mul]

theorem circuits_zero (p : Pairing n r) : circuitCount p 0 = 0 := by
  have he : circuits p 0 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨hc,ht⟩ := mem_circuits.mp hs
    exact (card_pos.mpr ht.2.1).ne' hc
  simp [circuitCount, he]

theorem eligiblePairs_zero (p : Pairing n r) :
    ((eligiblePairs p 0).card:ℝ) = 1 := by
  have he : eligiblePairs p 0 = {∅} := by
    ext s
    rw [mem_eligiblePairs, mem_singleton, card_eq_zero]
    exact ⟨fun h => h.1, fun h => by simp [h,Eligible]⟩
  simp [he]

end Virial.RandomMatching
