import Virial.RandomSimpleCycles

/-! Graph cycles on two labelled parts. A link is an oriented occurrence
of an undirected edge. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift
open Inventory

abbrev Row (n : ℕ) := Fin n ⊕ Fin n
abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Edges (n : ℕ) := Finset (Edge n)

variable {n : ℕ} {s : Edges n} {x y z w : Row n}

def cross : Row n → Row n → Prop
  | .inl _, .inr _ | .inr _, .inl _ => True
  | _, _ => False

def tag : Row n → Row n → Edge n
  | .inl a, .inr b => (a,b)
  | .inr b, .inl a => (a,b)
  | .inl a, .inl b | .inr a, .inr b => (a,b)

def link (s : Edges n) (x y : Row n) := cross x y ∧ tag x y ∈ s

theorem tag_comm (h : cross x y) : tag y x = tag x y := by
  cases x <;> cases y <;> simp_all [cross,tag]

theorem cross_comm (h : cross x y) : cross y x := by
  cases x <;> cases y <;> simp_all [cross]

theorem cross_ne (h : cross x y) : x ≠ y := by
  rintro rfl
  cases x <;> exact h

theorem tag_eq (h : cross x y) (g : cross z w) (e : tag x y = tag z w) :
    (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  cases x <;> cases y <;> cases z <;> cases w <;>
    simp_all [cross,tag] <;> tauto

theorem link.symm (h : link s x y) : link s y x :=
  ⟨cross_comm h.1,(tag_comm h.1).symm ▸ h.2⟩

theorem closed_alt {α β : Type} [DecidableEq β] (f : α → β) (T : Finset α) :
    (∀ i, (T.filter (fun e => f e = i)).card ≠ 1) ↔
      ∀ a ∈ T, ∃ b ∈ T, f b = f a ∧ b ≠ a := by
  constructor
  · intro h a ha
    by_contra! hn
    apply h (f a)
    rw [card_eq_one]
    refine ⟨a,?_⟩
    ext b
    rw [mem_singleton,mem_filter]
    exact ⟨fun hb => hn b hb.1 hb.2,by rintro rfl; exact ⟨ha,rfl⟩⟩
  · intro h i hi
    obtain ⟨a,ha⟩ := card_eq_one.mp hi
    have ht := mem_filter.mp (ha.symm ▸ mem_singleton_self a : a ∈ T.filter fun e => f e = i)
    obtain ⟨b,hb,he,hn⟩ := h a ht.1
    exact hn (mem_singleton.mp (ha ▸ (mem_filter.mpr ⟨hb,he.trans ht.2⟩ :
      b ∈ T.filter fun e => f e = i)))


theorem closed_link :
    ClosedRows (transposePair n) s ↔ ∀ x y, link s x y → ∃ z, link s y z ∧ z ≠ x := by
  have h (i : Fin n) :
      ((s.image (transposePair n)).filter (fun e => e.1 = i)).card =
        (s.filter (fun e => e.2 = i)).card := by
    rw [filter_image, card_image_of_injective _ (transposePair n).injective]
    rfl
  simp only [ClosedRows,Eligible,h]
  rw [closed_alt Prod.fst s,closed_alt Prod.snd s]
  constructor
  · rintro ⟨hl,hr⟩ (a|b) (c|d) ⟨hc,hm⟩
    · exact False.elim hc
    · obtain ⟨⟨x,y⟩,hx,he,hn⟩ := hr (a,d) hm
      change y = d at he
      subst y
      refine ⟨.inl x,⟨trivial,hx⟩,?_⟩
      exact fun he => hn (Prod.ext (Sum.inl.inj he) rfl)
    · obtain ⟨⟨x,y⟩,hx,he,hn⟩ := hl (c,b) hm
      change x = c at he
      subst x
      refine ⟨.inr y,⟨trivial,hx⟩,?_⟩
      exact fun he => hn (Prod.ext rfl (Sum.inr.inj he))
    · exact False.elim hc
  · intro ht
    constructor
    · rintro ⟨a,b⟩ hab
      obtain ⟨x,⟨hc,hm⟩,hn⟩ := ht (.inr b) (.inl a) ⟨trivial,hab⟩
      cases x with
      | inl => exact False.elim hc
      | inr d => exact ⟨(a,d),hm,rfl,fun h => hn (congrArg Sum.inr (congrArg Prod.snd h))⟩
    · rintro ⟨a,b⟩ hab
      obtain ⟨x,⟨hc,hm⟩,hn⟩ := ht (.inl a) (.inr b) ⟨trivial,hab⟩
      cases x with
      | inr => exact False.elim hc
      | inl d => exact ⟨(d,b),hm,rfl,fun h => hn (congrArg Sum.inl (congrArg Prod.fst h))⟩

end Virial.RandomMatching.Inverse.Lift
