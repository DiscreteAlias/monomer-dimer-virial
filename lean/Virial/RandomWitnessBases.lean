import Virial.RandomWitnessSpectrum

/-! Simple regular bipartite blocks, with connectivity certified by testing
whether a two-colouring that is constant along edges is constant everywhere. -/
noncomputable section
open Matrix Finset
open scoped Classical
namespace Virial.RandomMatching.Witness

variable {I J : Type} [Fintype I] [Fintype J] {d : ℕ}

def Binary (A : Matrix I I ℝ) : Prop := ∀ i j, A i j = 0 ∨ A i j = 1

structure Regular (d : ℕ) (A : Matrix I I ℝ) : Prop where
  binary : Binary A
  row : ∀ i, ∑ j, A i j = d
  col : ∀ j, ∑ i, A i j = d

def Linked (A : Matrix I I ℝ) : Prop :=
  ∀ p q : I → Prop, (∀ i j, A i j = 1 → (p i ↔ q j)) → ∀ i j, p i ↔ q j

theorem Regular.join {A : Matrix I I ℝ} {B : Matrix J J ℝ}
    (ha : Regular d A) (hb : Regular d B) : Regular d (Witness.join A B) where
  binary := by
    rintro (i|i) (j|j)
    · exact ha.binary i j
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact hb.binary i j
  row := by
    rintro (i|i) <;> simp [Witness.join, Fintype.sum_sum_type, ha.row, hb.row]
  col := by
    rintro (j|j) <;> simp [Witness.join, Fintype.sum_sum_type, ha.col, hb.col]

omit [Fintype I] in
theorem Binary.cover {A B : Matrix I I ℝ} (ha : Binary A) (hb : Binary B) :
    Binary (Witness.cover A B) := by
  rintro (i|i) (j|j)
  · exact ha i j
  · exact hb i j
  · exact hb i j
  · exact ha i j

theorem cover_regular {A B : Matrix I I ℝ} (ha : Binary A) (hb : Binary B)
    (h : Regular d (A + B)) : Regular d (cover A B) where
  binary := ha.cover hb
  row := by
    rintro (i|i) <;> simpa [cover, Fintype.sum_sum_type, sum_add_distrib, add_comm]
      using h.row i
  col := by
    rintro (j|j) <;> simpa [cover, Fintype.sum_sum_type, sum_add_distrib, add_comm]
      using h.col j

omit [Fintype I] in
theorem Linked.cover {A B : Matrix I I ℝ} (ha : Linked A)
    {x y : I} (hb : B x y = 1) : Linked (Witness.cover A B) := by
  intro p q h
  have hl := ha (fun i => p (.inl i)) (fun j => q (.inl j))
    (fun i j => h (.inl i) (.inl j))
  have hr := ha (fun i => p (.inr i)) (fun j => q (.inr j))
    (fun i j => h (.inr i) (.inr j))
  have h₁ := h (.inl x) (.inr y) hb
  have h₂ := h (.inr x) (.inl y) hb
  rintro (i|i) (j|j)
  · exact hl i j
  · exact (hl i y).trans ((hl x y).symm.trans (h₁.trans ((hr x y).symm.trans (hr x j))))
  · exact (hr i y).trans ((hr x y).symm.trans (h₂.trans ((hl x y).symm.trans (hl x j))))
  · exact hr i j

omit [Fintype I] in
theorem linked_cross {A : Matrix I I ℝ} {u v : I}
    (hr : ∀ j, A u j = 1) (hc : ∀ i, A i v = 1) : Linked A := by
  intro p q h i j
  exact (h i v (hc i)).trans ((h u v (hr v)).symm.trans (h u j (hr j)))

/-- Sufficient local conditions for the two nonidentity voltages. -/
structure Marking (d : ℕ) (E F G : Matrix I I ℝ) : Prop where
  base : Regular d (E + F + G)
  split : Binary E ∧ Binary F ∧ Binary G ∧ Binary (E + F) ∧ Binary (E + G) ∧ Binary (F + G)
  core : Linked E ∧ Linked (E + F) ∧ Linked (E + G)
  marks : ∃ x y z, F x y = 1 ∧ G x z = 1 ∧ (F + G) x y = 1

variable {E F G : Matrix I I ℝ}

theorem Marking.regular (h : Marking d E F G) :
    Regular d (three E F G) ∧ Regular d (twins E F G) := by
  obtain ⟨he, hf, hg, hef, heg, hfg⟩ := h.split
  have h₁ := cover_regular hef hg h.base
  have h₂ := cover_regular heg hf (show Regular d (E + G + F) by
    rw [add_right_comm]; exact h.base)
  have h₃ := cover_regular he hfg (show Regular d (E + (F + G)) by
    rw [← add_assoc]; exact h.base)
  have h₄ : Regular d (four E F G) := by
    have hz : Binary (0 : Matrix I I ℝ) := fun _ _ => Or.inl rfl
    apply cover_regular (he.cover hf) (hz.cover hg)
    simpa [cover, fromBlocks_add] using h₃
  exact ⟨(h₁.join h₂).join h₃, (h.base.join h.base).join h₄⟩

theorem Marking.blocks (h : Marking d E F G) :
    Linked (cover (E + F) G) ∧ Linked (cover (E + G) F) ∧
    Linked (cover E (F + G)) ∧ Linked (E + F + G) ∧ Linked (four E F G) := by
  obtain ⟨he, hef, heg⟩ := h.core
  obtain ⟨x,y,z,hf,hg,hfg⟩ := h.marks
  have hall : Linked (E + F + G) := by
    intro p q heq
    apply hef p q
    intro i j hij
    apply heq
    rcases h.base.binary i j with h0|h1
    · rw [Matrix.add_apply, hij] at h0
      rcases h.split.2.2.1 i j with hh|hh <;> linarith
    exact h1
  have hg' : cover (0 : Matrix I I ℝ) G (.inl x) (.inr z) = 1 := hg
  exact ⟨hef.cover hg, heg.cover hf, he.cover hfg, hall, (he.cover hf).cover hg'⟩

def flag [DecidableEq I] (x y : I) : Matrix I I ℝ :=
  Matrix.of fun i j => if i = x ∧ j = y then 1 else 0

def core [DecidableEq I] (x y z : I) : Matrix I I ℝ :=
  Matrix.of fun i j => if i = x ∧ (j = y ∨ j = z) then 0 else 1

theorem marked [DecidableEq I] {x y z : I} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Marking (Fintype.card I) (core x y z) (flag x y) (flag x z) := by
  have hb : core x y z + flag x y + flag x z = Matrix.of (fun _ _ : I => (1 : ℝ)) := by
    ext i j
    by_cases hi : i = x
    · by_cases hj : j = y
      · simp [core, flag, hi, hj, hyz]
      · by_cases hk : j = z <;> simp [core, flag, hi, hj, hk, Ne.symm hyz]
    · simp [core, flag, hi]
  constructor
  · rw [hb]
    constructor
    · exact fun _ _ => Or.inr rfl
    · intro i; simp
    · intro j; simp
  · clear hb
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro i j <;>
      by_cases hi : i = x <;> by_cases hj : j = y <;> by_cases hk : j = z <;>
      simp_all [core, flag]
  · refine ⟨?_,?_,?_⟩ <;> apply linked_cross (u := y) (v := x) <;>
      intro i <;> simp [core, flag, hxy, hxz, Ne.symm hxy]
  · exact ⟨x,y,z, by simp [flag], by simp [flag], by simp [flag, hyz]⟩

end Virial.RandomMatching.Witness
