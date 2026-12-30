import Virial.RandomConnectedFrozenCode

/-!
# Feedback code lengths for the original and rewired records, including no-op swaps
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

open CircuitParity
variable {n r j d : ℕ} {p q w : Pairing n r} {s t U D : EdgeSet n r}

theorem empty_coded (p : Pairing n r) : coded p ∅ 0 :=
  ⟨∅,by simp,fun _ ht _ _ => Subset.antisymm ht (empty_subset _)⟩

theorem single_cycle (hs : Circuit p s) : coded p s 1 := by
  obtain ⟨x,hx⟩ := hs.2.1
  refine ⟨{x},by simp,?_⟩
  intro t ht hc hd
  by_contra he
  have he' := hs.2.2 t ht hc (nonempty_iff_ne_empty.mpr he)
  exact disjoint_left.mp hd (he'.symm ▸ hx) (mem_singleton_self x)

theorem add_left (ha : coded q U d) (hu : U ⊆ s) (t : EdgeSet n r) (p : Pairing n r) :
    coded q (U ∪ t.image p) (d + deficit t s p) := by
  induction t using Finset.induction_on with
  | empty => simpa [deficit] using ha
  | @insert x t hx ih =>
    rw [image_insert,show U ∪ insert (p x) (t.image p) = insert (p x) (U ∪ t.image p) by
      ext; simp only [mem_insert,mem_union]; tauto,deficit_insert hx]
    by_cases h : p x ∈ forbidden t s p
    · rw [if_pos h,← Nat.add_assoc]
      exact coded_hit ih _
    rw [if_neg h,Nat.add_zero]
    refine coded_leaf ih _ (.inl ?_)
    intro hm
    apply h
    refine mem_product.mpr ⟨?_,mem_univ _⟩
    obtain ⟨z,hz,he⟩ := mem_image.mp hm
    rcases mem_union.mp hz with hz|hz
    · exact mem_union.mpr (.inr (mem_image.mpr ⟨z,hu hz,he⟩))
    exact mem_union.mpr (.inl (mem_image.mpr ⟨z,hz,he⟩))

theorem add_right (ha : coded p U d) (hu : U.image p ⊆ t) (s : EdgeSet n r) :
    coded p (s ∪ U) (deficit s t p + d) := by
  induction s using Finset.induction_on with
  | empty => simpa [deficit] using ha
  | @insert x s hx ih =>
    rw [show insert x s ∪ U = insert x (s ∪ U) by ext; simp only [mem_insert,mem_union]; tauto,deficit_insert hx]
    by_cases h : p x ∈ forbidden s t p
    · rw [if_pos h,Nat.add_right_comm]
      exact coded_hit ih _
    rw [if_neg h,Nat.add_zero]
    refine coded_leaf ih _ (.inr ?_)
    intro hm
    apply h
    refine mem_product.mpr ⟨?_,mem_univ _⟩
    rw [image_union] at hm
    obtain ⟨z,hz,he⟩ := mem_image.mp hm
    rcases mem_union.mp hz with hz|hz
    · exact mem_union.mpr (.inl (mem_image.mpr ⟨z,hz,he⟩))
    exact mem_union.mpr (.inr (mem_image.mpr ⟨z,hu hz,he⟩))

theorem old_rank (w p : Pairing n r) (s : EdgeSet n r) :
    coded p (queried w s p) (defects s (s.image w) p) := by
  have hl := add_left (empty_coded p) (empty_subset s) (s.image w) p.symm
  rw [empty_union,Nat.zero_add] at hl
  apply add_right hl
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  rw [p.apply_symm_apply]
  exact hz

theorem new_rank (p : Pairing n r) (hs : Circuit w s) :
    coded (force (word w s) p) (queried w s p) (1+defects s (s.image w) p) := by
  let q := force (word w s) p
  have hq : Fits (word w s) q := force_fits _ (consistent_of_fits (word_self w s)) p
  have hh := coded_local (single_cycle hs) ((word_fits_iff _ _ _).mp hq)
  exact coded_mono (add_left hh (Subset.refl s) (s.image w) p.symm)
    (by unfold defects; omega)

end Window
end Virial.RandomMatching.Connected
