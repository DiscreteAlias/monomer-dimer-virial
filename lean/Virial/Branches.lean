import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# The tree of simple paths

Words run backwards from their tip to the implicit starting vertex.
Invalid words have no incident edges.
-/

noncomputable section
namespace Virial.Spectral

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]

def tip (r : V) (l : List V) := l.headD r

def seen (r : V) (l : List V) := insert r l.toFinset

def Valid (G : SimpleGraph V) (r : V) : List V → Prop
  | [] => True
  | x :: l => Valid G r l ∧ G.Adj (tip r l) x ∧ x ∉ seen r l

open scoped Classical in
def children (G : SimpleGraph V) [G.LocallyFinite] (r : V) (l : List V) : Finset V :=
  if Valid G r l then (G.neighborFinset (tip r l)).filter (fun x => x ∉ seen r l) else ∅

lemma mem_children {r : V} {l : List V} {x : V} :
    x ∈ children G r l ↔ Valid G r (x :: l) := by
  by_cases h : Valid G r l <;>
    simp [children, Valid, h, SimpleGraph.mem_neighborFinset]

lemma tip_mem (r : V) (l : List V) : tip r l ∈ seen r l := by
  cases l <;> simp [tip, seen]

omit [G.LocallyFinite] in
lemma Valid.distance {E : Type*} [MetricSpace E] {p : V → E}
    (hu : ∀ x y, G.Adj x y → dist (p x) (p y) = 1) {r : V} {l : List V}
    (h : Valid G r l) {u : V} (hs : u ∈ seen r l) :
    dist (p (tip r l)) (p u) ≤ l.length := by
  induction l with
  | nil =>
    simp [seen] at hs
    simp [tip, hs]
  | cons x l ih =>
    rw [Valid] at h
    by_cases hx : u = x
    · change dist (p x) (p u) ≤ _
      rw [hx, dist_self]
      exact Nat.cast_nonneg _
    have hu' : u ∈ seen r l := by simpa [seen, hx] using hs
    change dist (p x) (p u) ≤ _
    refine (dist_triangle _ (p (tip r l)) _).trans ?_
    rw [hu _ _ h.2.1.symm, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
    exact add_le_add_left (ih h.1 hu') _

lemma children_root (G : SimpleGraph V) [G.LocallyFinite] (r : V) :
    children G r [] = G.neighborFinset r := by
  ext x
  rw [mem_children, SimpleGraph.mem_neighborFinset]
  simp only [Valid, tip, List.headD_nil, true_and, seen, List.toFinset_nil,
    Finset.mem_insert, Finset.notMem_empty, or_false]
  exact ⟨And.left, fun h => ⟨h, h.ne.symm⟩⟩

lemma children_le {n : ℕ} (hr : G.IsRegularOfDegree (n + 1)) (r x : V) (l : List V) :
    (children G r (x :: l)).card ≤ n := by
  by_cases h : Valid G r (x :: l)
  · rw [Valid] at h
    have hsub : children G r (x :: l) ⊆ (G.neighborFinset x).erase (tip r l) := by
      intro y hy
      rw [mem_children, Valid] at hy
      refine Finset.mem_erase.mpr ⟨?_, (G.mem_neighborFinset x y).mpr hy.2.1⟩
      intro he
      apply hy.2.2
      rw [he]
      have := tip_mem r l
      simp only [seen, List.toFinset_cons, Finset.mem_insert] at *
      tauto
    have ha := (G.mem_neighborFinset x _).mpr h.2.1.symm
    apply (Finset.card_le_card hsub).trans
    rw [Finset.card_erase_of_mem ha, SimpleGraph.card_neighborFinset_eq_degree, hr.degree_eq]
    exact le_rfl
  · simp [children, h]

end Virial.Spectral
