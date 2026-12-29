import Virial.RandomBicycleReweight
import Virial.RandomBicycleConnected

/-! Sheet permutations act on the paired table while keeping base
vertices and port numbers fixed. Every partial injection over the base
extends by successive transpositions. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle
open Inverse.Bass Inverse.Lift

variable {n N t : ℕ} {F : Base 9} {C : Chart F n N}

structure Slide (C : Chart F n N) where
  left : Shuffle n
  right : Shuffle n
  fixed : ∀ x, C.vertex (tags left right x) = C.vertex x

namespace Slide

def act (g : Slide C) := tags g.left g.right

def refl (C : Chart F n N) : Slide C :=
  ⟨Equiv.refl _,Equiv.refl _,by rintro (i|i) <;> rfl⟩

def follow (g h : Slide C) : Slide C where
  left := g.left.trans h.left
  right := g.right.trans h.right
  fixed := by
    intro x
    have he : tags (g.left.trans h.left) (g.right.trans h.right) x = h.act (g.act x) := by
      cases x <;> rfl
    rw [he]
    exact (h.fixed _).trans (g.fixed x)

def rev (g : Slide C) : Slide C where
  left := g.left.symm
  right := g.right.symm
  fixed := by
    intro x
    have he : tags g.left.symm g.right.symm x = g.act.symm x := by cases x <;> rfl
    rw [he,← g.fixed (g.act.symm x)]
    exact congrArg C.vertex (g.act.apply_symm_apply _)

theorem composed (g h : Slide C) (x : Vertex n) :
    (g.follow h).act x = h.act (g.act x) := by cases x <;> rfl

theorem reversed (g : Slide C) (x : Vertex n) : g.rev.act x = g.act.symm x := by
  cases x <;> rfl

theorem transposition {x y : Vertex n} (he : C.vertex x = C.vertex y) :
    ∃ g : Slide C, g.act x = y ∧ ∀ z, z ≠ x → z ≠ y → g.act z = z := by
  rcases common_side C he with ⟨i,j,rfl,rfl⟩|⟨i,j,rfl,rfl⟩
  · let g : Slide C := ⟨Equiv.swap i j,Equiv.refl _,by
      rintro (k|k)
      · exact row_swap (f := fun l => C.vertex (.inl l)) (i := i) (j := j) he k
      · rfl⟩
    refine ⟨g,congrArg Sum.inl (Equiv.swap_apply_left i j),?_⟩
    rintro (k|k) h1 h2
    · exact congrArg Sum.inl (Equiv.swap_apply_of_ne_of_ne
        (fun e => h1 (congrArg Sum.inl e)) (fun e => h2 (congrArg Sum.inl e)))
    · rfl
  · let g : Slide C := ⟨Equiv.refl _,Equiv.swap i j,by
      rintro (k|k)
      · rfl
      · exact row_swap (f := fun l => C.vertex (.inr l)) (i := i) (j := j) he k⟩
    refine ⟨g,congrArg Sum.inr (Equiv.swap_apply_left i j),?_⟩
    rintro (k|k) h1 h2
    · rfl
    · exact congrArg Sum.inr (Equiv.swap_apply_of_ne_of_ne
        (fun e => h1 (congrArg Sum.inr e)) (fun e => h2 (congrArg Sum.inr e)))

theorem extend (C : Chart F n N) (S : Finset (Vertex n)) (f : Vertex n → Vertex n)
    (hf : ∀ x ∈ S, C.vertex (f x) = C.vertex x)
    (hi : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) :
    ∃ g : Slide C, ∀ x ∈ S, g.act x = f x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨refl C,by simp⟩
  | @insert x S hx ih =>
    have hs := subset_insert x S
    obtain ⟨g,hg⟩ := ih (fun i h => hf i (hs h)) (fun i h j k => hi i (hs h) j (hs k))
    have he : C.vertex (g.act x) = C.vertex (f x) :=
      (g.fixed x).trans (hf _ (mem_insert_self _ _)).symm
    obtain ⟨k,hk,ht⟩ := transposition he
    refine ⟨g.follow k,?_⟩
    intro y hy
    rw [composed]
    rcases mem_insert.mp hy with rfl|h
    · exact hk
    have hne : y ≠ x := fun e => hx (e ▸ h)
    exact (ht _ (fun e => hne (g.act.injective e))
      (fun e => hne (hi y hy x (mem_insert_self _ _) ((hg y h).symm.trans e)))).trans (hg y h)

end Slide
end Virial.RandomMatching.Bicycle
