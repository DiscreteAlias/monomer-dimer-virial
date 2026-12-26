import Virial.Crystal
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The block network

One external involution joins opposite sides at a fixed label. Within a
block the two halves form a complete bipartite graph. The proofs of degree
and bipartiteness do not depend on the positions of the centers.
-/

noncomputable section

namespace Virial.Crystal

variable {n : ℕ} {X : Type*}

/-- Transitions on the black and white copies of the center index. -/
structure Wiring (X : Type*) (n : ℕ) where
  step : Bool → Color n → X → X
  back : ∀ b i x, step (!b) i (step b i x) = x

abbrev Port (X : Type*) (n : ℕ) := X × Bool × Color n

namespace Wiring

variable (w : Wiring X n)

def mate (u : Port X n) : Port X n :=
  (w.step u.2.1 u.2.2 u.1, !u.2.1, u.2.2)

theorem twice (u : Port X n) : w.mate (w.mate u) = u := by
  simp [mate, w.back]

def graph : SimpleGraph (Port X n) where
  Adj u v := (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2.1 ≠ v.2.2.1) ∨ v = w.mate u
  symm := by
    rintro u v (⟨h₁, h₂, h₃⟩ | rfl)
    · exact .inl ⟨h₁.symm, h₂.symm, h₃.symm⟩
    · exact .inr (w.twice u).symm
  loopless := ⟨by
    rintro ⟨x, b, i⟩ (h | h)
    · exact h.2.2 rfl
    · have e : b = !b := congrArg (fun z : Port X n => z.2.1) h
      cases b <;> contradiction⟩

theorem bipartite : w.graph.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk
    (fun u : Port X n => if u.2.1 = u.2.2.1 then (0 : Fin 2) else 1) ?_⟩
  rintro ⟨x, b, a, i⟩ ⟨y, c, d, j⟩ h
  change (x = y ∧ b = c ∧ a ≠ d) ∨ (_, c, d, j) = w.mate (x, b, a, i) at h
  rcases h with ⟨rfl, rfl, h⟩ | h
  · cases b <;> cases a <;> cases d <;> first | contradiction | decide
  · simp only [mate, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    cases b <;> cases a <;> decide

private def neighbor (u : Port X n) : Option (Fin n) → w.graph.neighborSet u
  | none => ⟨w.mate u, Or.inr rfl⟩
  | some j => ⟨(u.1, u.2.1, !u.2.2.1, j), Or.inl ⟨rfl, rfl, by
      change u.2.2.1 ≠ !u.2.2.1
      cases u.2.2.1 <;> decide⟩⟩

/-- The external neighbor corresponds to none, the internal ones to the
indices of the opposite half. -/
def neighbors (u : Port X n) : Option (Fin n) ≃ w.graph.neighborSet u := by
  apply Equiv.ofBijective (w.neighbor u)
  constructor
  · intro i j hij
    have e := congrArg Subtype.val hij
    rcases u with ⟨x, b, k⟩
    cases i <;> cases j <;> cases b <;> simp_all [neighbor, mate]
  · rcases u with ⟨x, b, a, i⟩
    rintro ⟨⟨y, c, d, j⟩, h⟩
    change (x = y ∧ b = c ∧ a ≠ d) ∨ (y, c, d, j) = w.mate (x, b, a, i) at h
    rcases h with ⟨rfl, rfl, h⟩ | h
    · refine ⟨some j, Subtype.ext ?_⟩
      cases a <;> cases d <;> first | contradiction | rfl
    · exact ⟨none, Subtype.ext h.symm⟩

instance finiteNeighbors : w.graph.LocallyFinite :=
  fun u => Fintype.ofEquiv _ (w.neighbors u)

theorem regular : w.graph.IsRegularOfDegree (n + 1) := by
  intro u
  rw [← SimpleGraph.card_neighborSet_eq_degree,
      ← Fintype.card_congr (w.neighbors u)]
  simp

theorem inside (x : X) (b : Bool) (i j : Color n) :
    w.graph.Reachable (x, b, i) (x, b, j) := by
  by_cases h : i.1 = j.1
  · let k : Color n := (!i.1, i.2)
    have ne : i.1 ≠ k.1 := by
      change i.1 ≠ !i.1
      cases i.1 <;> decide
    have a : w.graph.Adj (x, b, i) (x, b, k) := Or.inl ⟨rfl, rfl, ne⟩
    have z : w.graph.Adj (x, b, k) (x, b, j) := Or.inl ⟨rfl, rfl, h ▸ ne.symm⟩
    exact a.reachable.trans z.reachable
  · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, rfl, h⟩ :
      w.graph.Adj (x, b, i) (x, b, j))

theorem across (x : X) (b : Bool) (i j k : Color n) :
    w.graph.Reachable (x, b, i) (w.step b k x, !b, j) := by
  have h : w.graph.Adj (x, b, k) (w.step b k x, !b, k) := Or.inr rfl
  exact (w.inside x b i k).trans (h.reachable.trans (w.inside _ _ k j))

end Wiring

variable {E : Type*} [NormedAddCommGroup E] [NeZero n] (q : Color n → E)

def delta (i : Color n) : period q := ⟨q i - q (base n), diff_mem q i _⟩

def wiring : Wiring (period q) n where
  step b i x := if b then x - delta q i else x + delta q i
  back := by intro b i x; cases b <;> simp

abbrev graph : SimpleGraph (Site q) := (wiring q).graph

/-- Every two-step difference is reachable from every black center.
Closure induction allows arbitrary integer combinations of these moves. -/
theorem black_reachable (t : E) (ht : t ∈ period q) :
    ∀ x : period q, (graph q).Reachable (x, false, base n)
      (x + ⟨t, ht⟩, false, base n) := by
  induction ht using AddSubgroup.closure_induction with
  | mem t ht =>
    obtain ⟨⟨i, j⟩, rfl⟩ := ht
    intro x
    have h := ((wiring q).across x false (base n) (base n) i).trans
      ((wiring q).across (x + delta q i) true (base n) (base n) j)
    have e : x + delta q i - delta q j =
        x + (⟨q i - q j, diff_mem q i j⟩ : period q) := by
      apply Subtype.ext
      change (x : E) + (q i - q (base n)) - (q j - q (base n)) =
        x + (q i - q j)
      abel
    rw [← e]
    exact h
  | zero =>
    intro x
    change (graph q).Reachable _ (x + 0, false, base n)
    rw [add_zero]
    exact .rfl
  | add t u ht hu p r =>
    intro x
    change (graph q).Reachable _ (x + (⟨t, ht⟩ + ⟨u, hu⟩ : period q), false, base n)
    rw [← add_assoc]
    exact (p x).trans (r _)
  | neg t ht p =>
    intro x
    have h := p (x + -(⟨t, ht⟩ : period q))
    rw [add_assoc, neg_add_cancel, add_zero] at h
    exact h.symm

theorem connected : (graph q).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨(0, false, base n), ?_⟩
  rintro ⟨x, b, i⟩
  have h := black_reachable q x x.property 0
  rw [zero_add] at h
  cases b
  · exact h.trans ((wiring q).inside _ _ _ i)
  · have a := (wiring q).across x false (base n) i (base n)
    have e : delta q (base n) = 0 := Subtype.ext (sub_self _)
    change (graph q).Reachable _ (x + delta q (base n), true, i) at a
    rw [e, add_zero] at a
    exact h.trans a

end Virial.Crystal
