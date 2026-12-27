import Virial.RandomMark
import Virial.RandomRelabel
import Virial.RandomCircuit

/-!
# Decoupling disjoint selections

Local membership of a set S depends only on the restriction of the
permutation to S. Average twice, keeping the cross-image restriction,
and exchange the two lists on the second selection.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching

variable {n r : ℕ}
abbrev Selection (n r : ℕ) := Pairing n r → Finset (EdgeSet n r)

def LocalSel (F : Selection n r) : Prop :=
  ∀ s : EdgeSet n r, ∀ p q : Pairing n r, (∀ x ∈ s, p x = q x) → (s ∈ F p ↔ s ∈ F q)

theorem local_eligible (n r d : ℕ) :
    LocalSel (fun p : Pairing n r => eligiblePairs p d) := by
  intro s p q h
  simp only [mem_eligiblePairs, image_congr h]

theorem local_circuit (n r d : ℕ) :
    LocalSel (fun p : Pairing n r => circuits p d) := by
  intro s p q h
  have he (t : EdgeSet n r) (ht : t ⊆ s) : ClosedRows p t ↔ ClosedRows q t := by
    rw [ClosedRows, ClosedRows, image_congr (show ∀ x ∈ t, p x = q x from fun x hx => h x (ht hx))]
  simp only [mem_circuits, Circuit, he s Subset.rfl]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  exact forall_congr' fun t => forall_congr' fun ht => by rw [he t ht]

theorem apart_eq (F G : Finset (EdgeSet n r)) :
    apart F G = ∑ s ∈ F, ∑ t ∈ G, mark (Disjoint s t) := by
  rw [apart, ← mark_sum, sum_product]

def separated (F G : Selection n r) (p q z : Pairing n r) : ℝ :=
  ∑ s ∈ F p, ∑ t ∈ G z, mark (Disjoint s t) * mark (Disjoint (s.image p) (t.image q))

private theorem separated_full (F G : Selection n r) (p q z : Pairing n r) :
    separated F G p q z = ∑ s : EdgeSet n r, ∑ t : EdgeSet n r,
      mark (Disjoint s t) * mark (Disjoint (s.image p) (t.image q)) *
      (mark (s ∈ F p) * mark (t ∈ G z)) := by
  unfold separated
  rw [← mark_sum_mul (F p)]
  refine sum_congr rfl fun s _ => ?_
  rw [← mark_sum_mul (G z), mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private theorem avg2_sum {ι : Type*} (s : Finset ι) (f : ι → Pairing n r → Pairing n r → ℝ) :
    pairAvg (fun p => pairAvg (fun q => ∑ i ∈ s, f i p q)) =
      ∑ i ∈ s, pairAvg (fun p => pairAvg (f i p)) := by
  have he (p : Pairing n r) := pairAvg_sum s (fun i q => f i p q)
  simp only [he]
  exact pairAvg_sum s (fun i p => pairAvg (f i p))

private theorem avg2_swap {s t : EdgeSet n r} {F G : Selection n r}
    (hf : LocalSel F) (hg : LocalSel G) :
    pairAvg (fun p : Pairing n r => pairAvg (fun q : Pairing n r =>
      mark (Disjoint s t) * mark (Disjoint (s.image p) (t.image q)) *
      (mark (s ∈ F p) * mark (t ∈ G q)))) =
    pairAvg (fun p : Pairing n r => pairAvg (fun q : Pairing n r =>
      mark (Disjoint s t) * mark (Disjoint (s.image p) (t.image q)) *
      (mark (s ∈ F p) * mark (t ∈ G p)))) := by
  by_cases h : Disjoint s t
  · have hx := Relabel.exchange h (fun p => mark (s ∈ F p)) (fun q => mark (t ∈ G q))
      (fun p q e => congrArg mark (propext (hf s p q e)))
      (fun p q e => congrArg mark (propext (hg t p q e)))
    have hm (P : Prop) [Decidable P] (x : ℝ) : mark P * x = if P then x else 0 := by
      by_cases h : P <;> simp [h]
    simp only [mark_of_true h, one_mul, hm, pairAvg, ← sum_div]
    simp only [hm] at hx
    rw [hx]
  · simp only [mark_of_false h, zero_mul]

theorem pairAvg_separated {F G : Selection n r} (hf : LocalSel F) (hg : LocalSel G) :
    pairAvg (fun p => pairAvg (fun q => separated F G p q q)) =
    pairAvg (fun p => pairAvg (fun q => separated F G p q p)) := by
  simp only [separated_full]
  rw [avg2_sum, avg2_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [avg2_sum, avg2_sum]
  exact sum_congr rfl fun t _ => avg2_swap hf hg (s := s) (t := t)

end Virial.RandomMatching
