import Virial.RandomCounts

/-!
# Simple bipartite graphs with two labelled sides

Rows are finite neighbourhoods. A matching is a finite set of incident pairs with
both coordinate projections injective. Double counting gives Hall's condition for
a regular graph of positive degree. Restricting the resulting transversal supplies
all matching sizes up to and including the endpoint.
-/

noncomputable section
open Finset

namespace Virial.RandomMatching

/-- Each row records the positions of the ones in a binary adjacency matrix. -/
abbrev Adj (n : ℕ) := Fin n → Finset (Fin n)

def Regular {n : ℕ} (r : ℕ) (A : Adj n) : Prop :=
  (∀ x, (A x).card = r) ∧
  (∀ y, (univ.filter (fun x => y ∈ A x)).card = r)

/-- A row and a column are adjacent exactly when their sum modulo `n`
belongs to a chosen set of `r` residues. -/
theorem exists_regular {n r : ℕ} (hrn : r ≤ n) : ∃ A : Adj n, Regular r A := by
  by_cases hn : n = 0
  · subst n
    refine ⟨fun _ => ∅, ?_, ?_⟩ <;> intro x <;> exact Fin.elim0 x
  letI : NeZero n := ⟨hn⟩
  have hu : r ≤ (univ : Finset (Fin n)).card := by simpa using hrn
  obtain ⟨t, _, ht⟩ := exists_subset_card_eq hu
  let A : Adj n := fun x => t.image (fun z => z - x)
  have hc (x : Fin n) : (A x).card = r := by
    have hinj : Function.Injective (fun z : Fin n => z - x) := by
      intro a b h
      simpa using congrArg (fun z : Fin n => z + x) h
    exact (card_image_of_injective t hinj).trans ht
  refine ⟨A, hc, ?_⟩
  intro y
  have he : univ.filter (fun x => y ∈ A x) = A y := by
    ext x
    simp only [mem_filter, mem_univ, true_and, A, mem_image, sub_eq_iff_eq_add, add_comm x y]
  rw [he, hc]

def IsMatching {n : ℕ} (A : Adj n) (s : Finset (Fin n × Fin n)) : Prop :=
  (∀ e ∈ s, e.2 ∈ A e.1) ∧
  (∀ e ∈ s, ∀ d ∈ s, e.1 = d.1 → e = d) ∧
  (∀ e ∈ s, ∀ d ∈ s, e.2 = d.2 → e = d)

def matchingSets {n : ℕ} (A : Adj n) (i : ℕ) : Finset (Finset (Fin n × Fin n)) := by
  classical
  exact univ.filter (fun s => s.card = i ∧ IsMatching A s)

theorem mem_matchingSets {n i : ℕ} {A : Adj n} {s : Finset (Fin n × Fin n)} :
    s ∈ matchingSets A i ↔ s.card = i ∧ IsMatching A s := by
  classical
  simp [matchingSets]

def matchingCount {n : ℕ} (A : Adj n) (i : ℕ) : ℝ := (matchingSets A i).card

theorem matchingCount_zero {n : ℕ} (A : Adj n) : matchingCount A 0 = 1 := by
  have he : matchingSets A 0 = {∅} := by
    ext s
    rw [mem_matchingSets, card_eq_zero, mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl
      simp [IsMatching]
  simp [matchingCount, he]

theorem matchingCount_one {n r : ℕ} {A : Adj n} (hA : Regular r A) :
    matchingCount A 1 = (r : ℝ) * n := by
  let E : Finset (Fin n × Fin n) := univ.filter (fun e => e.2 ∈ A e.1)
  have hE : E.card = r * n := by
    calc
      E.card = ∑ e : Fin n × Fin n, (if e.2 ∈ A e.1 then (1 : ℕ) else 0) := by
        simp [E]
      _ = ∑ x : Fin n, ∑ y : Fin n, (if y ∈ A x then (1 : ℕ) else 0) := by
        rw [Fintype.sum_prod_type]
      _ = ∑ _x : Fin n, r := by
        apply sum_congr rfl
        intro x _
        have he : univ.filter (fun y => y ∈ A x) = A x := by ext y; simp
        simpa only [sum_boole, Nat.cast_id, he] using hA.1 x
      _ = r * n := by simp [Nat.mul_comm]
  have hsets : matchingSets A 1 = E.image (fun e => ({e} : Finset (Fin n × Fin n))) := by
    ext s
    rw [mem_matchingSets, mem_image]
    constructor
    · rintro ⟨h, hs⟩
      obtain ⟨e, rfl⟩ := card_eq_one.mp h
      refine ⟨e, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      exact hs.1 e (mem_singleton_self _)
    · rintro ⟨e, he, rfl⟩
      have ha : e.2 ∈ A e.1 := (mem_filter.mp he).2
      simp [IsMatching, ha]
  have hinj : Function.Injective (fun e : Fin n × Fin n => ({e} : Finset (Fin n × Fin n))) := by
    intro e d h
    simpa using h
  rw [matchingCount, hsets, card_image_of_injective _ hinj, hE, Nat.cast_mul]

/-- The row and column conditions give Hall's inequalities by counting incident pairs. -/
theorem regular_hall {n r : ℕ} {A : Adj n} (hr : 0 < r) (hA : Regular r A)
    (s : Finset (Fin n)) : s.card ≤ (s.biUnion A).card := by
  have h : s.card * r ≤ (s.biUnion A).card * r := by
    apply Finset.card_mul_le_card_mul (fun (x y : Fin n) => y ∈ A x)
    · intro x hx
      rw [← hA.1 x]
      apply card_le_card
      intro y hy
      change y ∈ (s.biUnion A).filter (fun z => z ∈ A x)
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨x, hx, hy⟩, hy⟩
    · intro y _
      rw [← hA.2 y]
      apply card_le_card
      intro x hx
      change x ∈ s.filter (fun z => y ∈ A z) at hx
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  exact le_of_mul_le_mul_right h hr

theorem matchingCount_pos {n r : ℕ} {A : Adj n} (hr : 0 < r) (hA : Regular r A)
    (i : ℕ) (hi : i ≤ n) : 0 < matchingCount A i := by
  obtain ⟨f, hf, hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective A).mp (regular_hall hr hA)
  have hi' : i ≤ (univ : Finset (Fin n)).card := by simpa using hi
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq hi'
  have hinj : Function.Injective (fun x => (x, f x)) := by
    intro x y h
    exact congrArg Prod.fst h
  have hc : (s.image (fun x => (x, f x))).card = i :=
    (card_image_of_injective s hinj).trans hs
  unfold matchingCount
  apply Nat.cast_pos.mpr
  apply card_pos.mpr
  refine ⟨_, mem_matchingSets.mpr ⟨hc, ?_, ?_, ?_⟩⟩
  · intro e he
    obtain ⟨x, _, rfl⟩ := mem_image.mp he
    exact hmem x
  · intro e he d hd hed
    obtain ⟨x, _, rfl⟩ := mem_image.mp he
    obtain ⟨y, _, rfl⟩ := mem_image.mp hd
    change x = y at hed
    rw [hed]
  · intro e he d hd hed
    obtain ⟨x, _, rfl⟩ := mem_image.mp he
    obtain ⟨y, _, rfl⟩ := mem_image.mp hd
    have hxy : x = y := hf hed
    rw [hxy]

theorem graphSeq_initial {n r : ℕ} {A : Adj n}
    (hn : 0 < n) (hr : 0 < r) (hA : Regular r A) :
    graphSeq n r (matchingCount A) 0 = 0 ∧ graphSeq n r (matchingCount A) 1 = 0 :=
  ⟨graphSeq_zero n r (matchingCount_zero A), graphSeq_one hn hr (matchingCount_one hA)⟩

theorem diff_matchingCounts {n r i k : ℕ} {A : Adj n}
    (hr : 0 < r) (hA : Regular r A) (hk : 2 ≤ k) (hik : i+k ≤ n) :
    diff k (graphSeq n r (matchingCount A)) i =
      diff k (dRef n r) i + diff k (residual n r (matchingCount A)) i ∧
    diff k (virialSeq (matchingCount A)) i =
      diff k (uRef n r) i - diff k (residual n r (matchingCount A)) i :=
  ⟨diff_graphSeq hr (matchingCount_pos hr hA) hk hik,
    diff_virialSeq hr (matchingCount_pos hr hA) hk hik⟩

end Virial.RandomMatching
