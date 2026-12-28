import Virial.RandomLiftLink
import Mathlib.Data.Fin.Basic
import Virial.RandomBassDarts
import Mathlib.Algebra.Group.Fin.Basic

/-! A simple cyclic word and the edge set it represents. -/
noncomputable section
open Finset
open scoped Classical Fin.NatCast
namespace Virial.RandomMatching.Inverse.Lift
open Inventory

variable {n k : ℕ} [NeZero k] {a : Fin k → Row n} {x y : Row n}

def support (a : Fin k → Row n) := univ.image (fun i => tag (a i) (a (i+1)))

structure RingWord (a : Fin k → Row n) : Prop where
  inj : Function.Injective a
  flip : ∀ i, cross (a i) (a (i+1))
  skip : ∀ i, a (i+1+1) ≠ a i

namespace RingWord
variable (h : RingWord a)
include h

theorem edge (i : Fin k) : link (support a) (a i) (a (i+1)) :=
  ⟨h.flip i,mem_image.mpr ⟨i,mem_univ i,rfl⟩⟩

theorem card : (support a).card = k := by
  have he : Function.Injective (fun i => tag (a i) (a (i+1))) := by
    intro i j he
    rcases tag_eq (h.flip i) (h.flip j) he with hh|hh
    · exact h.inj hh.1
    · have hj := h.inj hh.2
      exact (h.skip i (by rw [hj]; exact hh.1.symm)).elim
  rw [support,card_image_of_injective _ he,card_univ,Fintype.card_fin]

theorem directed (he : link (support a) x y) :
    ∃ i, (x = a i ∧ y = a (i+1)) ∨ (x = a (i+1) ∧ y = a i) := by
  obtain ⟨i,_,hi⟩ := mem_image.mp he.2
  exact ⟨i, tag_eq he.1 (h.flip i) hi.symm⟩


theorem prev (i : Fin k) : link (support a) (a i) (a (i-1)) := by
  simpa using (h.edge (i-1)).symm

theorem closed : ClosedRows (transposePair n) (support a) := by
  apply closed_link.mpr
  intro x y he
  obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h.directed he
  · exact ⟨_,h.edge (i+1),h.skip i⟩
  · exact ⟨_,h.prev i,(by simpa using (h.skip (i-1)).symm)⟩

theorem extension (i : Fin k) (he : link (support a) (a (i+1)) y)
    (hy : y ≠ a i) : y = a (i+1+1) := by
  obtain ⟨j,⟨hj,rfl⟩|⟨hj,rfl⟩⟩ := h.directed he
  · rw [h.inj hj]
  · exact (hy (congrArg a (add_right_cancel (h.inj hj)).symm)).elim


theorem circuit : Circuit (transposePair n) (support a) := by
  refine ⟨h.closed,⟨_,(h.edge 0).2⟩,?_⟩
  intro t ht hc hn
  obtain ⟨e,he⟩ := hn
  obtain ⟨j,_,rfl⟩ := mem_image.mp (ht he)
  have hs (l : ℕ) : link t (a (j+l)) (a (j+l+1)) := by
    induction l with
    | zero => simpa using (show link t (a j) (a (j+1)) from ⟨h.flip j,he⟩)
    | succ l ih =>
      obtain ⟨z,hz,hne⟩ := closed_link.mp hc _ _ ih
      have hu := h.extension (j+l) ⟨hz.1,ht hz.2⟩ hne
      rw [hu] at hz
      simpa only [Nat.cast_succ,← add_assoc] using hz
  apply Subset.antisymm ht
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  have hl := hs (i-j).val
  have hi : (((i-j).val : ℕ) : Fin k) = i-j := by ext; simp
  rw [hi,show j+(i-j)=i by abel] at hl
  exact hl.2

end RingWord
end Virial.RandomMatching.Inverse.Lift
