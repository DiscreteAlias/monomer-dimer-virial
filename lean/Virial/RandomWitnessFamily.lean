import Virial.RandomWitnessComponents

/-! Realize arbitrarily many cospectral bases at each fixed degree. -/
noncomputable section
open Matrix SimpleGraph
open scoped Classical
namespace Virial.RandomMatching.Witness

structure Base (d : ℕ) where
  side : Type
  [finite : Fintype side]
  [decide : DecidableEq side]
  mat : Matrix side side ℝ
  regular : Regular d mat

attribute [instance] Base.finite Base.decide

variable {d : ℕ}

namespace Base

def width (A : Base d) := Fintype.card A.side
def asGraph (A : Base d) := graph A.mat
def value (A : Base d) := spectrum A.mat

theorem actual_spectrum {A B : Base d} (h : ∀ t, A.value t = B.value t) :
    (A.asGraph.adjMatrix ℝ).charpoly = (B.asGraph.adjMatrix ℝ).charpoly := by
  unfold asGraph
  rw [actual A.regular.binary, actual B.regular.binary]
  exact cospectral h

def nil (d : ℕ) : Base d where
  side := Fin 0
  mat := 0
  regular := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

def plus (A B : Base d) : Base d where
  side := A.side ⊕ B.side
  mat := Witness.join A.mat B.mat
  regular := A.regular.join B.regular

def copies (A : Base d) : ℕ → Base d → Base d
  | 0, B => B
  | n+1, B => plus A (copies A n B)

theorem width_copies (A B : Base d) (n : ℕ) :
    (A.copies n B).width = n * A.width + B.width := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    change Fintype.card (A.side ⊕ (A.copies n B).side) = _
    rw [Fintype.card_sum]
    change A.width + (A.copies n B).width = _
    rw [ih]
    ring

theorem value_copies (A B : Base d) (n : ℕ) (t : ℝ) :
    (A.copies n B).value t = A.value t ^ n * B.value t := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    change spectrum (Witness.join A.mat (A.copies n B).mat) t = _
    rw [spectrum_join]
    change A.value t * (A.copies n B).value t = _
    rw [ih, pow_succ]
    ring

theorem mass_copies (A B : Base d) (n : ℕ) :
    mass (A.copies n B).asGraph = n * mass A.asGraph + mass B.asGraph := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    change mass (graph (Witness.join A.mat (A.copies n B).mat)) = _
    rw [mass_join]
    change mass A.asGraph + mass (A.copies n B).asGraph = _
    rw [ih, Nat.cast_succ]
    ring

theorem rho_eq (A : Base d) :
    rho A.asGraph = 2 * (A.width : ℝ) * mass A.asGraph := by
  rw [rho, Fintype.card_sum, Nat.cast_add, two_mul]
  rfl

end Base

/-- A pair carries the mass of the actual graph, independently of the chosen sides. -/
structure Pair (d : ℕ) where
  left : Base d
  right : Base d
  lw : left.width = 6*d
  rwid : right.width = 6*d
  values : ∀ t, left.value t = right.value t
  lm : mass left.asGraph = 3 / (4*(d:ℝ))
  rm : mass right.asGraph = 9 / (8*(d:ℝ))

def build {I : Type} [Fintype I] [DecidableEq I] {E F G : Matrix I I ℝ}
    (h : Marking d E F G) (hc : Fintype.card I = d) (hd : 3 ≤ d) : Pair d where
  left := {side := _, mat := three E F G, regular := h.regular.1}
  right := {side := _, mat := twins E F G, regular := h.regular.2}
  lw := by simp [Base.width, Fintype.card_sum, hc]; omega
  rwid := by simp [Base.width, Fintype.card_sum, hc]; omega
  values := klein_values E F G
  lm := by
    obtain ⟨h₁,h₂,h₃,_,_⟩ := h.blocks
    change mass (graph (three E F G)) = _
    rw [three, mass_join, mass_join, h₁.mass_graph, h₂.mass_graph, h₃.mass_graph]
    simp only [Fintype.card_sum, hc, Nat.cast_add]
    have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    field_simp
    ring
  rm := by
    obtain ⟨_,_,_,h₁,h₂⟩ := h.blocks
    change mass (graph (twins E F G)) = _
    rw [twins, mass_join, mass_join, h₁.mass_graph, h₂.mass_graph]
    simp only [Fintype.card_sum, hc, Nat.cast_add]
    have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    field_simp
    ring

def explicitPair (hd : 3 ≤ d) : Pair d :=
  let x : Fin d := ⟨0, by omega⟩
  let y : Fin d := ⟨1, by omega⟩
  let z : Fin d := ⟨2, by omega⟩
  have h := marked (x := x) (y := y) (z := z) (by simp [x,y]) (by simp [x,z]) (by simp [y,z])
  build (d := d) (by simpa only [Fintype.card_fin] using h :
    Marking d (core x y z) (flag x y) (flag x z)) (Fintype.card_fin d) hd

namespace Pair
variable (P : Pair d)

theorem scores (hd : 3 ≤ d) :
    rho P.left.asGraph = 9 ∧ rho P.right.asGraph = 27/2 := by
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [Base.rho_eq, Base.rho_eq, P.lw, P.rwid, P.lm, P.rm]
  push_cast
  constructor <;> field_simp <;> ring

theorem not_iso (hd : 3 ≤ d) : ¬Nonempty (P.left.asGraph ≃g P.right.asGraph) := by
  rintro ⟨e⟩
  have h := rho_iso e
  rw [(P.scores hd).1, (P.scores hd).2] at h
  norm_num at h

def member (m i : ℕ) : Base d := P.left.copies (m-i) (P.right.copies i (Base.nil d))

variable {m i j : ℕ}

theorem width (hi : i ≤ m) : (P.member m i).width = m * (6*d) := by
  rw [member, Base.width_copies, Base.width_copies, P.lw, P.rwid]
  rw [show (Base.nil d).width = 0 by simp [Base.width, Base.nil], add_zero, ← Nat.add_mul,
    Nat.sub_add_cancel hi]

theorem spectral (hi : i ≤ m) (hj : j ≤ m) :
    ((P.member m i).asGraph.adjMatrix ℝ).charpoly =
    ((P.member m j).asGraph.adjMatrix ℝ).charpoly := by
  apply Base.actual_spectrum
  intro t
  simp only [member, Base.value_copies, P.values, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel hi, Nat.sub_add_cancel hj]

theorem score (hd : 3 ≤ d) (hi : i ≤ m) :
    rho (P.member m i).asGraph = 9 * (m:ℝ)^2 + 9/2 * m * i := by
  have he : mass (Base.nil d).asGraph = 0 := by
    simp [mass, Base.nil]
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [Base.rho_eq, P.width hi, member, Base.mass_copies, Base.mass_copies, P.lm, P.rm, he]
  push_cast [Nat.cast_sub hi]
  field_simp
  ring

theorem separate (hd : 3 ≤ d) (hij : i < j) (hj : j ≤ m) :
    rho (P.member m i).asGraph < rho (P.member m j).asGraph := by
  rw [P.score hd (hij.le.trans hj), P.score hd hj]
  have hm : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hh : (i:ℝ) < j := by exact_mod_cast hij
  gcongr

end Pair
theorem bipartite (A : Base d) : Inverse.Bass.Signs A.asGraph := by
  refine ⟨Sum.elim (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ)), ?_, ?_⟩
  · rintro (i|i) <;> norm_num
  · rintro (i|i) (j|j) <;> simp [Base.asGraph, graph, adjacency]

/-- For every d ≥ 3 obtain m+1 concrete simple regular bipartite graphs
of common side size 6dm. They have equal adjacency characteristic polynomials
and different reciprocal component statistics, even up to uncoloured
graph isomorphism. The case m = 1 gives the scores 9 and 27/2. -/
theorem every_degree (hd : 3 ≤ d) (m : ℕ) :
    ∃ F : Fin (m+1) → Base d,
      (∀ i, (F i).width = m * (6*d) ∧
        (F i).asGraph.IsRegularOfDegree d ∧ Inverse.Bass.Signs (F i).asGraph ∧
        rho (F i).asGraph = 9 * (m:ℝ)^2 + 9/2 * m * (i.val:ℝ)) ∧
      (∀ i j, ((F i).asGraph.adjMatrix ℝ).charpoly =
        ((F j).asGraph.adjMatrix ℝ).charpoly) ∧
      (∀ i j, i < j → rho (F i).asGraph < rho (F j).asGraph ∧
        ¬Nonempty ((F i).asGraph ≃g (F j).asGraph)) := by
  let P := explicitPair hd
  refine ⟨fun i => P.member m i.val, ?_, ?_, ?_⟩
  · intro i
    have hi : i.val ≤ m := Nat.le_of_lt_succ i.isLt
    exact ⟨P.width hi, (P.member m i.val).regular.graph_regular,
      bipartite _, P.score hd hi⟩
  · intro i j
    exact P.spectral (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
  · intro i j hij
    have lt := P.separate hd (show i.val < j.val from hij) (Nat.le_of_lt_succ j.isLt)
    exact ⟨lt, fun ⟨e⟩ => lt.ne (rho_iso e)⟩

end Virial.RandomMatching.Witness
