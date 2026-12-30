import Virial.RandomWitnessBases
import Mathlib.Combinatorics.SimpleGraph.Sum

/-! Graph-intrinsic component statistic. Using all vertices makes the
quantity invariant even under isomorphisms interchanging the sides. -/
noncomputable section
open Matrix Finset SimpleGraph
open scoped Classical
namespace Virial.RandomMatching.Witness
variable {I J : Type}

def graph (A : Matrix I I ℝ) : SimpleGraph (I ⊕ I) where
  Adj x y := adjacency A x y = 1
  symm := by rintro (i|i) (j|j) <;> simp [adjacency]
  loopless := ⟨by rintro (i|i) <;> simp [adjacency]⟩

theorem actual {A : Matrix I I ℝ} (h : Binary A) :
    (graph A).adjMatrix ℝ = adjacency A := by
  ext x y
  have hb : adjacency A x y = 0 ∨ adjacency A x y = 1 := by
    rcases x with i|i <;> rcases y with j|j
    · exact Or.inl rfl
    · exact h i j
    · exact h j i
    · exact Or.inl rfl
  rw [adjMatrix_apply]
  change (if adjacency A x y = 1 then (1 : ℝ) else 0) = _
  rcases hb with h₀|h₁
  · simp [h₀]
  · simp [h₁]

theorem Linked.connected {A : Matrix I I ℝ} (h : Linked A) : (graph A).Preconnected := by
  have hcross (i j : I) : (graph A).Reachable (.inl i) (.inr j) := by
    let P := (graph A).Reachable (.inl i)
    have he : ∀ x y, A x y = 1 → (P (.inl x) ↔ P (.inr y)) := by
      intro x y e
      have a : (graph A).Adj (.inl x) (.inr y) := e
      exact ⟨fun r => r.trans a.reachable, fun r => r.trans a.reachable.symm⟩
    exact (h (fun x => P (.inl x)) (fun y => P (.inr y)) he i j).mp .rfl
  rintro (i|i) (j|j)
  · exact (hcross i i).trans (hcross j i).symm
  · exact hcross i j
  · exact (hcross j i).symm
  · exact (hcross i i).symm.trans (hcross i j)

theorem preserve {G : SimpleGraph I} (p : I → Prop)
    (h : ∀ x y, G.Adj x y → p x → p y) {u v : I}
    (r : G.Reachable u v) (hu : p u) : p v := by
  rw [reachable_iff_reflTransGen] at r
  induction r with
  | refl => exact hu
  | tail _ he ih => exact h _ _ he ih

variable (G : SimpleGraph I) (H : SimpleGraph J)

theorem reach_ll (x y : I) :
    (G ⊕g H).Reachable (.inl x) (.inl y) ↔ G.Reachable x y := by
  constructor
  · intro r
    apply preserve (G := G ⊕g H) (Sum.elim (G.Reachable x) (fun _ => False)) _ r
      (Reachable.refl x)
    rintro (i|i) (j|j) h hi
    · exact hi.trans (show G.Adj i j from h).reachable
    · cases h
    · cases hi
    · cases hi
  · intro r
    exact r.map (Embedding.sumInl (G := G) (H := H)).toHom

theorem reach_lr (x : I) (y : J) : ¬ (G ⊕g H).Reachable (.inl x) (.inr y) := by
  intro r
  apply preserve (G := G ⊕g H) (Sum.elim (fun _ => True) (fun _ => False)) _ r trivial
  rintro (i|i) (j|j) h hi
  · trivial
  · cases h
  · cases hi
  · cases hi

theorem reach_rr (x y : J) :
    (G ⊕g H).Reachable (.inr x) (.inr y) ↔ H.Reachable x y := by
  rw [← Iso.reachable_iff (φ := Iso.sumComm (G := G) (H := H))]
  exact reach_ll H G x y

def shuffle : ((I ⊕ J) ⊕ (I ⊕ J)) ≃ ((I ⊕ I) ⊕ (J ⊕ J)) where
  toFun
    | .inl (.inl i) => .inl (.inl i)
    | .inl (.inr j) => .inr (.inl j)
    | .inr (.inl i) => .inl (.inr i)
    | .inr (.inr j) => .inr (.inr j)
  invFun
    | .inl (.inl i) => .inl (.inl i)
    | .inr (.inl j) => .inl (.inr j)
    | .inl (.inr i) => .inr (.inl i)
    | .inr (.inr j) => .inr (.inr j)
  left_inv := by rintro ((_|_)|(_|_)) <;> rfl
  right_inv := by rintro ((_|_)|(_|_)) <;> rfl

def joinIso (A : Matrix I I ℝ) (B : Matrix J J ℝ) :
    graph (Witness.join A B) ≃g graph A ⊕g graph B where
  toEquiv := shuffle
  map_rel_iff' := by
    rintro ((i|i)|(i|i)) ((j|j)|(j|j)) <;>
      simp [shuffle, graph, adjacency, Witness.join, SimpleGraph.sum]

variable [Fintype I] [Fintype J]

theorem Regular.graph_regular {A : Matrix I I ℝ} {d : ℕ} (h : Regular d A) :
    (graph A).IsRegularOfDegree d := by
  intro x
  have he := SimpleGraph.adjMatrix_mulVec_const_apply (G := graph A) (v := x) (a := (1 : ℝ))
  rw [actual h.binary, mul_one] at he
  have hx : (↑((graph A).degree x) : ℝ) = d := by
    rw [← he]
    cases x <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, adjacency, h.row, h.col]
  exact_mod_cast hx

def size (x : I) : ℝ := ∑ y, if G.Reachable x y then (1 : ℝ) else 0
def mass : ℝ := ∑ x, ((size G x)⁻¹)^2
def rho : ℝ := Fintype.card I * mass G

theorem mass_iso {G : SimpleGraph I} {H : SimpleGraph J} (e : G ≃g H) : mass G = mass H := by
  have hh (x : I) : e.toEquiv x = e x := rfl
  have hs (x : I) : size H (e x) = size G x := by
    unfold size
    rw [← Equiv.sum_comp e.toEquiv]
    simp only [hh, Iso.reachable_iff]
  unfold mass
  rw [← Equiv.sum_comp e.toEquiv]
  simp only [hh, hs]

theorem rho_iso {G : SimpleGraph I} {H : SimpleGraph J} (e : G ≃g H) : rho G = rho H := by
  rw [rho, rho, mass_iso e, Fintype.card_congr e.toEquiv]

theorem mass_sum : mass (G ⊕g H) = mass G + mass H := by
  have rl (y : J) (x : I) : ¬(G ⊕g H).Reachable (.inr y) (.inl x) :=
    fun h => reach_lr G H x y h.symm
  simp [mass, size, Fintype.sum_sum_type, reach_ll, reach_rr, reach_lr, rl]

theorem mass_join (A : Matrix I I ℝ) (B : Matrix J J ℝ) :
    mass (graph (Witness.join A B)) = mass (graph A) + mass (graph B) := by
  rw [mass_iso (joinIso A B), mass_sum]

theorem Linked.mass_graph {A : Matrix I I ℝ} (h : Linked A) :
    mass (graph A) = ((Fintype.card I : ℝ) + Fintype.card I)⁻¹ := by
  have hp : ∀ x y, (graph A).Reachable x y := h.connected
  have aux (x : ℝ) : x * x⁻¹ ^ 2 = x⁻¹ := by
    by_cases hx : x = 0
    · simp [hx]
    field_simp
  simp [mass, size, hp, -inv_pow, aux]

end Virial.RandomMatching.Witness
