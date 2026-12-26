import Virial.Hex
import Virial.Network

/-!
# The connected six-dimensional lift

The jump is computed at the black endpoint. In period coordinates its
increment is independent of the starting translate. Six short words
therefore certify the full translation subgroup of the reachable component.
-/

namespace Virial.Hex

def phase (b : Bool) (k : Phase) (i : Label) : Phase :=
  if i.1 then k else if b then k - 1 else k + 1

def inc (b : Bool) (k : Phase) (i : Label) : Triple :=
  let l := phase b k i
  let v := if b then -jump l i else jump k i
  unLattice (rep b k + v - rep (!b) l)

private theorem reverse_data :
    ∀ (b : Bool) (k : Phase) (p : Bool) (j : Phase),
      phase (!b) (phase b k (p,j)) (p,j) = k ∧
      inc b k (p,j) + inc (!b) (phase b k (p,j)) (p,j) = 0 := by
  decide

def wiring : Virial.Crystal.Wiring Index 3 where
  step b i x := (phase b x.1 i, x.2 + inc b x.1 i)
  back := by
    rintro b ⟨p, j⟩ ⟨k, z⟩
    obtain ⟨hk, hz⟩ := reverse_data b k p j
    change (phase (!b) (phase b k (p,j)) (p,j),
      z + inc b k (p,j) + inc (!b) (phase b k (p,j)) (p,j)) = (k, z)
    rw [hk, add_assoc, hz, add_zero]

def center (x : Index) (b : Bool) := lattice x.2 + rep b x.1

private theorem jump_data :
    ∀ (k : Phase) (p : Bool) (j : Phase),
      lattice (inc false k (p,j)) + rep true (phase false k (p,j)) =
        rep false k + jump k (p,j) := by
  decide

/-- Matching edges have their prescribed raw displacements. -/
theorem jump_eq (x : Index) (i : Label) :
    center (wiring.step false i x) true = center x false + jump x.1 i := by
  rcases i with ⟨p, j⟩
  change lattice (x.2 + inc false x.1 (p,j)) + rep true (phase false x.1 (p,j)) =
    lattice x.2 + rep false x.1 + jump x.1 (p,j)
  rw [map_add, add_assoc, jump_data, add_assoc]

private def a (i : Phase) : Label := (false, i)
private def b (i : Phase) : Label := (true, i)

/-- End phase, side and total translation of a word of labels. -/
private def follow : List Label → Phase → Bool → Phase × Bool × Triple
  | [], k, c => (k, c, 0)
  | i :: w, k, c =>
    let r := follow w (phase c k i) (!c)
    (r.1, r.2.1, inc c k i + r.2.2)

private theorem walk_word (w : List Label) (k : Phase) (c : Bool) (z : Triple) :
    wiring.graph.Reachable ((k, z), c, a 0)
      (((follow w k c).1, z + (follow w k c).2.2), (follow w k c).2.1, a 0) := by
  induction w generalizing k c z with
  | nil =>
    simp only [follow, add_zero]
    exact wiring.inside _ _ _ _
  | cons i w ih =>
    simp only [follow, ← add_assoc]
    exact (wiring.across (k, z) c (a 0) (a 0) i).trans
      (ih (phase c k i) (!c) (z + inc c k i))

/-- Translations accessible at every phase-zero black center. -/
private def moves : AddSubgroup Triple where
  carrier := {d | ∀ z : Triple,
    wiring.graph.Reachable ((0, z), false, a 0) ((0, z + d), false, a 0)}
  zero_mem' := by
    intro z
    rw [add_zero]
    exact wiring.inside _ _ _ _
  add_mem' := by
    intro d e hd he z
    rw [← add_assoc]
    exact (hd z).trans (he (z + d))
  neg_mem' := by
    intro d hd z
    have h := hd (z + -d)
    rw [add_assoc, neg_add_cancel, add_zero] at h
    exact h.symm

private theorem word_move (w : List Label) (d : Triple)
    (h : follow w 0 false = (0, false, d)) : d ∈ moves := by
  intro z
  have hw := walk_word w 0 false z
  rw [h] at hw
  exact hw

private theorem all_moves (z : Triple) : z ∈ moves := by
  have h₁ := word_move [a 0, a 1] e₁ (by decide)
  have h₂ := word_move [a 1, a 2] e₂ (by decide)
  have h₃ := word_move [b 0, b 1] e₃ (by decide)
  have h₄ := word_move [b 1, b 2] e₄ (by decide)
  have h₅ := word_move [a 0, a 1, b 0, a 0, a 1, b 0] e₅ (by decide)
  have h₆ := word_move [a 0, b 0, a 1, b 2, a 2, b 1] e₆ (by decide)
  rw [expand z]
  exact moves.add_mem (moves.add_mem (moves.add_mem (moves.add_mem (moves.add_mem
    (moves.zsmul_mem h₁ _) (moves.zsmul_mem h₂ _)) (moves.zsmul_mem h₃ _))
    (moves.zsmul_mem h₄ _)) (moves.zsmul_mem h₅ _)) (moves.zsmul_mem h₆ _)

private theorem to_phase (k : Phase) (c : Bool) :
    ∃ w, follow w 0 false = (k, c, 0) := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl | rfl <;> cases c
  · exact ⟨[], by decide⟩
  · exact ⟨[b 0], by decide⟩
  · exact ⟨[a 0, b 0], by decide⟩
  · exact ⟨[a 0], by decide⟩
  · exact ⟨[a 0, b 0, a 0, b 0], by decide⟩
  · exact ⟨[a 0, b 0, a 0], by decide⟩

/-- The six coordinate translations and six phase representatives suffice
to reach every port of the lifted graph. -/
theorem connected : wiring.graph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨((0, 0), false, a 0), ?_⟩
  rintro ⟨⟨k, z⟩, c, i⟩
  have hz : ∀ y : Triple, wiring.graph.Reachable ((0, y), false, a 0)
      ((0, y + z), false, a 0) := all_moves z
  have h := hz 0
  rw [zero_add] at h
  obtain ⟨w, hw⟩ := to_phase k c
  have hp := walk_word w 0 false z
  simp only [hw, add_zero] at hp
  exact h.trans (hp.trans (wiring.inside (k, z) c (a 0) i))

end Virial.Hex
