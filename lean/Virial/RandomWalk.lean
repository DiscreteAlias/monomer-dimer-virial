import Virial.RandomExchange

/-!
# Counting exchanges on the subset slice
Retain an element outside a set and remove one element of the set.
Only the exchanges entering or leaving the second set change the overlap.
-/

noncomputable section
open Finset
namespace Virial.RandomMatching

variable {α : Type*} [DecidableEq α] [Fintype α]

def exchanges (S : Finset α) (F : Finset α → ℝ) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ Sᶜ, (F (S.image (Equiv.swap x y)) - F S)

omit [Fintype α] in
theorem exchange_image {S : Finset α} {x y : α} (hx : x ∈ S) (hy : y ∉ S) :
    S.image (Equiv.swap x y) = insert y (S.erase x) := by
  ext z
  have hxy : x ≠ y := by rintro rfl; exact hy hx
  by_cases hz : z = x
  · subst z
    rw [mem_image, mem_insert, mem_erase]
    constructor
    · rintro ⟨a,ha,he⟩
      have e := (Equiv.swap x y).injective (he.trans (Equiv.swap_apply_right x y).symm)
      exact (hy (e ▸ ha)).elim
    · simp [hxy]
  by_cases hz' : z = y
  · subst z
    exact iff_of_true (mem_image.mpr ⟨x,hx,Equiv.swap_apply_left _ _⟩) (mem_insert_self _ _)
  have he : Equiv.swap x y z = z := Equiv.swap_apply_of_ne_of_ne hz hz'
  rw [mem_image, mem_insert, mem_erase]
  constructor
  · rintro ⟨a,ha,hea⟩
    have e : a = z := (Equiv.swap x y).injective (hea.trans he.symm)
    exact Or.inr ⟨hz,e ▸ ha⟩
  · exact fun h => ⟨z, (h.resolve_left hz').2, he⟩

omit [Fintype α] in
theorem exchange_delta (S T : Finset α) (f : ℕ → ℝ) {x y : α}
    (hx : x ∈ S) (hy : y ∉ S) :
    let t := (S ∩ T).card
    f ((S.image (Equiv.swap x y) ∩ T).card) - f t =
    if x ∈ T then (if y ∈ T then 0 else f (t-1) - f t)
    else (if y ∈ T then f (t+1) - f t else 0) := by
  rw [exchange_image hx hy]
  dsimp only
  have h₁ : S.erase x ∩ T = (S ∩ T).erase x := by
    ext u
    simp only [mem_inter, mem_erase, and_assoc]
  have h₂ : y ∉ S.erase x ∩ T := by simp [hy]
  by_cases hxt : x ∈ T
  · have hmem : x ∈ S ∩ T := mem_inter.mpr ⟨hx,hxt⟩
    rw [if_pos hxt]
    by_cases hyt : y ∈ T
    · have e : insert y (S.erase x) ∩ T = insert y (S.erase x ∩ T) := by
        ext z
        simp only [mem_inter, mem_insert]
        grind
      rw [if_pos hyt, e, card_insert_of_notMem h₂, h₁, card_erase_of_mem hmem,
        Nat.sub_add_cancel (card_pos.mpr ⟨x,hmem⟩), sub_self]
    · have e : insert y (S.erase x) ∩ T = S.erase x ∩ T := by
        ext z
        simp only [mem_inter, mem_insert]
        grind
      rw [if_neg hyt, e, h₁, card_erase_of_mem hmem]
  · rw [if_neg hxt]
    have he : S.erase x ∩ T = S ∩ T := h₁.trans (erase_eq_of_notMem (by simp [hxt]))
    by_cases hyt : y ∈ T
    · have e : insert y (S.erase x) ∩ T = insert y (S.erase x ∩ T) := by
        ext z
        simp only [mem_inter, mem_insert]
        grind
      rw [if_pos hyt, e, card_insert_of_notMem h₂, he]
    · have e : insert y (S.erase x) ∩ T = S.erase x ∩ T := by
        ext z
        simp only [mem_inter, mem_insert]
        grind
      rw [if_neg hyt, e, he, sub_self]

omit [Fintype α] in
private theorem sum_cases (U T : Finset α) (a b : ℝ) :
    (∑ z ∈ U, if z ∈ T then a else b) =
      ((U ∩ T).card:ℝ)*a + ((U.card:ℝ) - (U ∩ T).card)*b := by
  have h : (U.filter (fun z => z ∈ T)) = U ∩ T := by ext; simp
  calc
    _ = ∑ z ∈ U, ((if z ∈ T then a-b else 0)+b) := by
      refine sum_congr rfl fun z _ => ?_
      split <;> ring
    _ = _ := by rw [sum_add_distrib, ← sum_filter, h, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul]; ring

theorem exchanges_radial {n : ℕ} (S T : Finset α) (hS : S.card = n) (hT : T.card = n)
    (f : ℕ → ℝ) :
    exchanges S (fun U => f (U ∩ T).card) =
      walk (Fintype.card α) n f (S ∩ T).card := by
  let t := (S ∩ T).card
  have hc : ((Sᶜ ∩ T).card:ℝ) = (n:ℝ) - t := by
    have he : Sᶜ ∩ T = T \ (S ∩ T) := by
      ext z
      simp only [mem_inter, mem_compl, mem_sdiff]
      tauto
    rw [he, card_sdiff_of_subset inter_subset_right, Nat.cast_sub (card_le_card inter_subset_right), hT]
  have hd : (Sᶜ.card:ℝ) = (Fintype.card α:ℝ) - n := by
    rw [card_compl, Nat.cast_sub (card_le_univ S), hS]
  let a := (∑ y ∈ Sᶜ, if y ∈ T then (0:ℝ) else f (t-1) - f t)
  let b := (∑ y ∈ Sᶜ, if y ∈ T then f (t+1) - f t else 0)
  calc
    _ = ∑ x ∈ S, if x ∈ T then a else b := by
      refine sum_congr rfl fun x hx => ?_
      by_cases h : x ∈ T
      · rw [if_pos h]
        refine sum_congr rfl fun y hy => ?_
        simpa only [h, if_true] using exchange_delta S T f hx (mem_compl.mp hy)
      · rw [if_neg h]
        refine sum_congr rfl fun y hy => ?_
        simpa only [if_neg h] using exchange_delta S T f hx (mem_compl.mp hy)
    _ = _ := by
      unfold a b
      rw [sum_cases, sum_cases, sum_cases, hc, hd, hS]
      unfold t walk
      ring

theorem exchanges_sum {β : Type*} [Fintype β] (S : Finset α) (F : β → Finset α → ℝ) :
    exchanges S (fun U => ∑ p, F p U) = ∑ p, exchanges S (F p) := by
  simp only [exchanges, ← sum_sub_distrib]
  rw [sum_comm (s := (univ : Finset β))]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]

end Virial.RandomMatching
