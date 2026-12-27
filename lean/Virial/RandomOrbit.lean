import Mathlib

/-!
# Permutations of pairs of subsets

The two membership bits partition the ground set into four regions.
Equal subset sizes and equal intersection sizes make the corresponding
regions equinumerous. Bijections on those regions assemble into one
permutation of the ground set.
-/

noncomputable section
open Finset

namespace Virial.RandomMatching

private def orbitTag {α : Type*} [DecidableEq α] (A B : Finset α) (x : α) : Bool × Bool :=
  (decide (x ∈ A), decide (x ∈ B))

private theorem orbit_card {α : Type*} [Fintype α] [DecidableEq α]
    (A B C D : Finset α) (ha : A.card = C.card) (hb : B.card = D.card)
    (ht : (A ∩ B).card = (C ∩ D).card) (v : Bool × Bool) :
    Fintype.card {x : α // orbitTag A B x = v} =
      Fintype.card {x : α // orbitTag C D x = v} := by
  have h₀₀ (X Y : Finset α) :
      univ.filter (fun x => orbitTag X Y x = (false,false)) = univ \ (X ∪ Y) := by
    ext x
    by_cases hx : x ∈ X <;> by_cases hy : x ∈ Y <;> simp [orbitTag, hx, hy]
  have h₀₁ (X Y : Finset α) :
      univ.filter (fun x => orbitTag X Y x = (false,true)) = Y \ X := by
    ext x
    by_cases hx : x ∈ X <;> by_cases hy : x ∈ Y <;> simp [orbitTag, hx, hy]
  have h₁₀ (X Y : Finset α) :
      univ.filter (fun x => orbitTag X Y x = (true,false)) = X \ Y := by
    ext x
    by_cases hx : x ∈ X <;> by_cases hy : x ∈ Y <;> simp [orbitTag, hx, hy]
  have h₁₁ (X Y : Finset α) :
      univ.filter (fun x => orbitTag X Y x = (true,true)) = X ∩ Y := by
    ext x
    by_cases hx : x ∈ X <;> by_cases hy : x ∈ Y <;> simp [orbitTag, hx, hy]
  rw [Fintype.card_subtype, Fintype.card_subtype]
  obtain ⟨i,j⟩ := v
  cases i <;> cases j
  · rw [h₀₀ A B, h₀₀ C D, card_sdiff_of_subset (subset_univ (A ∪ B)),
      card_sdiff_of_subset (subset_univ (C ∪ D)), card_union, card_union, ha, hb, ht]
  · rw [h₀₁ A B, h₀₁ C D, card_sdiff, card_sdiff, hb, ht]
  · rw [h₁₀ A B, h₁₀ C D, card_sdiff, card_sdiff, inter_comm B A, inter_comm D C, ha, ht]
  · rw [h₁₁ A B, h₁₁ C D, ht]

private theorem orbit_image {α : Type*} [DecidableEq α] (p : Equiv.Perm α)
    (A C : Finset α) (h : ∀ x, decide (p x ∈ C) = decide (x ∈ A)) :
    A.image p = C := by
  have hm (x : α) : p x ∈ C ↔ x ∈ A := by
    have he := h x
    by_cases hx : x ∈ A <;> by_cases hy : p x ∈ C <;> simp [hx, hy] at he ⊢
  ext y
  rw [mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (hm x).mpr hx
  · intro hy
    refine ⟨p.symm y, (hm _).mp ?_, p.apply_symm_apply y⟩
    rwa [Equiv.apply_symm_apply]

/-- A pair of finite sets is determined up to a simultaneous permutation by
the two sizes and the size of their intersection. -/
theorem orbit_equiv {α : Type*} [Fintype α] [DecidableEq α] (A B C D : Finset α)
    (ha : A.card = C.card) (hb : B.card = D.card) (ht : (A ∩ B).card = (C ∩ D).card) :
    ∃ p : Equiv.Perm α, A.image p = C ∧ B.image p = D := by
  let e : ∀ v : Bool × Bool, {x : α // orbitTag A B x = v} ≃
      {x : α // orbitTag C D x = v} :=
    fun v => Fintype.equivOfCardEq (orbit_card A B C D ha hb ht v)
  let p : Equiv.Perm α := Equiv.ofFiberEquiv (f := orbitTag A B) (g := orbitTag C D) e
  have hp (x : α) : orbitTag C D (p x) = orbitTag A B x :=
    Equiv.ofFiberEquiv_map (f := orbitTag A B) (g := orbitTag C D) e x
  refine ⟨p, orbit_image p A C ?_, orbit_image p B D ?_⟩
  · intro x
    have he := congrArg Prod.fst (hp x)
    exact he
  · intro x
    have he := congrArg Prod.snd (hp x)
    exact he

end Virial.RandomMatching
