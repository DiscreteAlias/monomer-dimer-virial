import Virial.RandomBicycleAnchor
import Virial.RandomBicycleReweight

/-! The canonical common restriction of every critical pair occurs in
the rooted table. Two distinct seed vertices always suffice. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle.Explore
open Inverse.Lift

variable {n t h : ℕ} {p q : Pairing n 9} {s : EdgeSet n 9}

def core (a : Joint n) : Datum n := (a.1.1 ∩ a.1.2,cut (a.1.1 ∩ a.1.2) a.2)

def covers (a : Datum n) (D : Finset (Vertex n)) :=
  D ⊆ vertices a.2 a.1 ∧ Supported a.2 a.1 D ∧ Reached a.2 a.1 D

def cores (n h : ℕ) : Finset (Datum n) :=
  univ.filter fun a => a.2 ∈ reps a.1 ∧ a.1.card = h ∧ (vertices a.2 a.1).card = h ∧
    ∃ D ∈ (univ : Finset (Vertex n)).powersetCard 2, covers a D

theorem covers_move {D E : Finset (Vertex n)} (he : ∀ x ∈ s, p x = q x)
    (hd : D ⊆ E) (hv : E ⊆ vertices p s) (hu : Supported p s D) (hr : Reached p s D) :
    covers (s,q) E := by
  have hv' := same_vertices he
  refine ⟨hv.trans hv'.le,?_,?_⟩
  · intro w hw hm
    have h := hu w (hv'.ge hw) (fun h0 => hm (hd h0))
    change 2 ≤ deg q s w
    cases w with
    | inl i => exact h
    | inr i =>
      change 2 ≤ (row (s.image q) i).card
      rw [← image_congr he]
      exact h
  · intro u hu' hu''
    obtain ⟨w,hw,hw'⟩ := hr u hu' hu''
    have he₁ : ∀ x ∈ u, p x = q x := fun x hx => he x (hu' hx)
    have he₂ : ∀ x ∈ s \ u, p x = q x := fun x hx => he x (mem_sdiff.mp hx).1
    exact ⟨w,(same_vertices he₁).le hw,hw'.imp (fun h => hd h) (fun h => (same_vertices he₂).le h)⟩

theorem two_vertices (p : Pairing n 9) (hs : s.Nonempty) : 2 ≤ (vertices p s).card := by
  obtain ⟨i,hi⟩ := hs
  have h1 := left_vertex p hi
  have h2 := right_vertex p hi
  have h : ({Sum.inl i.1,Sum.inr (p i).1} : Finset (Vertex n)) ⊆ vertices p s :=
    insert_subset h1 (singleton_subset_iff.mpr h2)
  simpa using card_le_card h

theorem core_mem {a : Joint n} (ha : a ∈ twoTable t critical) :
    core a ∈ cores n (a.1.1 ∩ a.1.2).card := by
  obtain ⟨_,hl,hr,hc⟩ := two_row ha
  let s := a.1.1 ∩ a.1.2
  obtain ⟨he,hn,hd,hu,hv⟩ := anchor (mem_family.mp hl).1 (mem_family.mp hr).1 hc
  have hs : s.Nonempty := by
    have hh : (vertices a.2 s).Nonempty := hn.mono inter_subset_left
    exact card_pos.mp (he.symm ▸ card_pos.mpr hh)
  obtain ⟨E,h1,h2,h3⟩ := exists_subsuperset_card_eq
    (show seeds a.2 a.1.1 s ⊆ vertices a.2 s from inter_subset_left) hd (two_vertices a.2 hs)
  exact mem_filter.mpr ⟨mem_univ _,cut_mem _ _,rfl,
    (congrArg Finset.card (same_vertices (cut_eq s a.2))).trans he.symm,
    E,mem_powersetCard.mpr ⟨subset_univ _,h3⟩,
    covers_move (fun x hx => (cut_eq s a.2 x hx).symm) h1 h2 hu hv⟩

end Virial.RandomMatching.Bicycle.Explore
