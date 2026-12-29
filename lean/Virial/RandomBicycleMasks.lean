import Virial.RandomBicycleRematch

/-!
# Counting all deletion masks for a fixed rematched subset

A new edge needs the old preimage of its right endpoint to be removed.
Its left endpoint may be that same preimage. Counting the union once
retains the full dependence on this intersection.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle
open Inverse.Estimation Inverse.Lift Inverse.Noise

variable {n d m : ℕ} {p q : Pairing n d} {D R s : EdgeSet n d}

def masks (m : ℕ) (G H : EdgeSet n d) : Finset (EdgeSet n d) :=
  (univ.powersetCard m).filter fun D => Disjoint G D ∧ H ⊆ D

theorem mem_masks {G H : EdgeSet n d} :
    D ∈ masks m G H ↔ D.card = m ∧ Disjoint G D ∧ H ⊆ D := by
  simp [masks]

theorem masks_card {G H : EdgeSet n d} (hd : Disjoint G H) (m : ℕ) :
    (masks m G H).card =
    if H.card ≤ m then (n*d - (G.card + H.card)).choose (m - H.card) else 0 := by
  by_cases h : H.card ≤ m
  · rw [if_pos h]
    let T : EdgeSet n d := univ \ (G ∪ H)
    have ht : T.card = n*d - (G.card + H.card) := by
      rw [show T = univ \ (G ∪ H) by rfl,card_sdiff_of_subset (subset_univ _),
        card_union_of_disjoint hd]
      simp
    rw [← ht,← card_powersetCard]
    refine card_bij (fun D _ => D \ H) ?_ ?_ ?_
    · intro D hD
      obtain ⟨he,hg,hh⟩ := mem_masks.mp hD
      refine mem_powersetCard.mpr ⟨?_,by rw [card_sdiff_of_subset hh,he]⟩
      intro x hx
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨mem_univ _,fun hu =>
        disjoint_left.mp hg ((mem_union.mp hu).resolve_right hb) ha⟩
    · intro D hD E hE he
      change D \ H = E \ H at he
      rw [← sdiff_union_of_subset (mem_masks.mp hD).2.2,he,
        sdiff_union_of_subset (mem_masks.mp hE).2.2]
    · intro B hB
      obtain ⟨hb,hc⟩ := mem_powersetCard.mp hB
      have hbh : Disjoint B H := disjoint_left.mpr fun x hx hv =>
        (mem_sdiff.mp (hb hx)).2 (mem_union_right _ hv)
      refine ⟨B ∪ H,mem_masks.mpr ⟨?_,?_,subset_union_right⟩,?_⟩
      · rw [card_union_of_disjoint hbh,hc,Nat.sub_add_cancel h]
      · refine disjoint_left.mpr fun x hx hy => ?_
        rcases mem_union.mp hy with h1|h1
        · exact (mem_sdiff.mp (hb h1)).2 (mem_union_left _ hx)
        · exact disjoint_left.mp hd hx h1
      · change (B ∪ H) \ H = B
        rw [union_sdiff_right,Finset.sdiff_eq_self_iff_disjoint.mpr hbh]
  · rw [if_neg h,card_eq_zero]
    exact not_nonempty_iff_eq_empty.mp fun ⟨D,hD⟩ =>
      h ((card_le_card (mem_masks.mp hD).2.2).trans_eq (mem_masks.mp hD).1)

def forced (p q : Pairing n d) (R : EdgeSet n d) :=
  R ∪ R.image (q.trans p.symm)

def retained (p q : Pairing n d) (s R : EdgeSet n d) :=
  ∀ x ∈ s \ R, q x = p x

theorem forced_size (p q : Pairing n d) (R : EdgeSet n d) :
    (forced p q R).card + (R ∩ R.image (q.trans p.symm)).card = 2*R.card := by
  rw [forced,card_union_add_card_inter,card_image_of_injective _ (q.trans p.symm).injective,two_mul]

theorem disjoint_forced (h : retained p q s R) : Disjoint (s \ R) (forced p q R) := by
  refine disjoint_left.mpr fun x hx hh => ?_
  apply (mem_sdiff.mp hx).2
  rcases mem_union.mp hh with h1|h1
  · exact h1
  obtain ⟨y,hy,he⟩ := mem_image.mp h1
  have he' : (q.trans p.symm) x = x := by simp [h x hx]
  exact (q.trans p.symm).injective (he.trans he'.symm) ▸ hy

theorem masks_iff (hr : R ⊆ s) (hd : D.card = m) :
    (s ∩ D = R ∧ maskOK D p q s) ↔
      retained p q s R ∧ D ∈ masks m (s \ R) (forced p q R) := by
  rw [mask_iff,mem_masks]
  constructor
  · rintro ⟨rfl,ha,hb⟩
    refine ⟨?_,hd,?_,?_⟩
    · intro x hx
      obtain ⟨hs,hn⟩ := mem_sdiff.mp hx
      exact ha _ (mem_sdiff.mpr ⟨hs,fun hv => hn (mem_inter.mpr ⟨hs,hv⟩)⟩)
    · exact disjoint_left.mpr fun x hx hv =>
        (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,hv⟩)
    · intro x hx
      rcases mem_union.mp hx with h|h
      · exact (mem_inter.mp h).2
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact hb _ hy
  · rintro ⟨ha,_,hg,hh⟩
    have hr' : R ⊆ D := subset_union_left.trans hh
    have he : s ∩ D = R := by
      refine Subset.antisymm ?_ (subset_inter hr hr')
      intro x hx
      by_contra hn
      exact disjoint_left.mp hg (mem_sdiff.mpr ⟨(mem_inter.mp hx).1,hn⟩) (mem_inter.mp hx).2
    refine ⟨he,?_,?_⟩
    · intro x hx
      exact ha _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun h => (mem_sdiff.mp hx).2 (hr' h)⟩)
    · rw [he]
      exact fun x hx => hh (mem_union_right _ (mem_image_of_mem (q.trans p.symm) hx))

end Virial.RandomMatching.Bicycle
