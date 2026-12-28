import Virial.RandomCircuit
import Virial.RandomOccupRows

/-!
# Minimal circuits have two edges at each occupied vertex

Erase one edge. A subset of what remains is determined by the parities
of its row sizes on both sides, with one left row omitted. Indeed equal
parities would give a symmetric difference with only even degrees. Its
total size is even by the right rows, recovering the omitted left parity.
Minimality of the circuit forces this proper symmetric difference to be
empty. Counting codes shows that the number of edges is at most the
number of occupied vertices. Minimum degree two then forces equality.
-/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching

variable {n r : ℕ} {p : Pairing n r} {s : EdgeSet n r}

namespace CircuitParity

def parityRows (R : Finset (Fin n)) (t : EdgeSet n r) : Finset (Fin n) :=
  R.filter (fun i => (t.filter (fun x => x.1 = i)).card % 2 = 1)

def edgeXor (s t : EdgeSet n r) : EdgeSet n r := (s ∪ t) \ (s ∩ t)

theorem image_delta (p : Pairing n r) (s t : EdgeSet n r) :
    (edgeXor s t).image p = edgeXor (s.image p) (t.image p) := by
  ext y
  obtain ⟨x,rfl⟩ := p.surjective y
  simp only [edgeXor, mem_sdiff, mem_union, mem_inter, mem_image,
    p.injective.eq_iff, exists_eq_right]

theorem delta_row (s t : EdgeSet n r) {R : Finset (Fin n)}
    (he : parityRows R s = parityRows R t) {i : Fin n} (hi : i ∈ R) :
    2 ∣ ((edgeXor s t).filter (fun x => x.1 = i)).card := by
  have h : i ∈ parityRows R s ↔ i ∈ parityRows R t := by rw [he]
  simp only [parityRows, mem_filter, hi, true_and] at h
  let a := s.filter (fun x => x.1 = i)
  let b := t.filter (fun x => x.1 = i)
  have hd : (edgeXor s t).filter (fun x => x.1 = i) = (a ∪ b) \ (a ∩ b) := by
    ext x
    simp only [edgeXor, a, b, mem_sdiff, mem_union, mem_inter, mem_filter]
    tauto
  rw [hd, card_sdiff_of_subset (show a ∩ b ⊆ a ∪ b from
    fun _ hx => mem_union.mpr (Or.inl (mem_inter.mp hx).1))]
  have hc := card_union_add_card_inter a b
  change a.card % 2 = 1 ↔ b.card % 2 = 1 at h
  omega

theorem even_total (t : EdgeSet n r)
    (h : ∀ i ∈ occupiedRows t, 2 ∣ (t.filter (fun x => x.1 = i)).card) :
    2 ∣ t.card := by
  rw [← sum_occupiedRows t]
  exact Finset.dvd_sum h

theorem eligible_of_even (t : EdgeSet n r)
    (h : ∀ i ∈ occupiedRows t, 2 ∣ (t.filter (fun x => x.1 = i)).card) :
    Eligible t := by
  intro i hi
  have := h i (mem_occupiedRows.mpr (by omega))
  omega

theorem eligible_omitting (t : EdgeSet n r) (i : Fin n) (ht : 2 ∣ t.card)
    (h : ∀ j ∈ (occupiedRows t).erase i, 2 ∣ (t.filter (fun x => x.1 = j)).card) :
    Eligible t := by
  apply eligible_of_even
  intro j hj
  by_cases he : j = i
  · subst j
    have hh : 2 ∣ ∑ j ∈ (occupiedRows t).erase i, (t.filter (fun x => x.1 = j)).card :=
      Finset.dvd_sum h
    have hs := sum_occupiedRows t
    rw [← sum_erase_add _ _ hj] at hs
    omega
  · exact h j (mem_erase.mpr ⟨he,hj⟩)

theorem delta_subset {u v t : EdgeSet n r} (hu : u ⊆ t) (hv : v ⊆ t) :
    edgeXor u v ⊆ t :=
  sdiff_subset.trans (union_subset hu hv)

theorem occupied_subset {u t : EdgeSet n r} (hu : u ⊆ t) : occupiedRows u ⊆ occupiedRows t :=
  image_mono _ hu

theorem eq_of_codes (hs : Circuit p s) {x : Fin n × Fin r} (hx : x ∈ s)
    {u v : EdgeSet n r} (hu : u ⊆ s.erase x) (hv : v ⊆ s.erase x)
    (hl : parityRows ((occupiedRows s).erase x.1) u = parityRows ((occupiedRows s).erase x.1) v)
    (hr : parityRows (occupiedRows (s.image p)) (u.image p) =
          parityRows (occupiedRows (s.image p)) (v.image p)) : u = v := by
  have hd := delta_subset hu hv
  have ht := hd.trans (erase_subset _ _)
  have hright : ∀ j ∈ occupiedRows ((edgeXor u v).image p),
      2 ∣ (((edgeXor u v).image p).filter (fun a => a.1 = j)).card := by
    intro j hj
    have hj' := occupied_subset (image_mono p ht) hj
    rw [image_delta]
    exact delta_row _ _ hr hj'
  have htot := even_total _ hright
  rw [card_image_of_injective _ p.injective] at htot
  have hleft : Eligible (edgeXor u v) := by
    refine eligible_omitting _ x.1 htot ?_
    intro i hi
    obtain ⟨hne,hmem⟩ := mem_erase.mp hi
    exact delta_row _ _ hl (mem_erase.mpr ⟨hne,occupied_subset ht hmem⟩)
  have he : ¬ (edgeXor u v).Nonempty := by
    intro hn
    have heq := hs.2.2 _ ht ⟨hleft,eligible_of_even _ hright⟩ hn
    have hh : x ∈ edgeXor u v := heq.symm ▸ hx
    exact (mem_erase.mp (hd hh)).1 rfl
  ext a
  have ha : a ∉ edgeXor u v := fun h => he ⟨a,h⟩
  simp only [edgeXor,mem_sdiff,mem_union,mem_inter] at ha
  tauto

theorem card_bound (hs : Circuit p s) :
    s.card ≤ (occupiedRows s).card + (occupiedRows (s.image p)).card := by
  obtain ⟨x,hx⟩ := hs.2.1
  have hx' : x.1 ∈ occupiedRows s := mem_image.mpr ⟨x,hx,rfl⟩
  let L := (occupiedRows s).erase x.1
  let R := occupiedRows (s.image p)
  let H := (s.erase x).powerset
  let f (u : EdgeSet n r) := (parityRows L u, parityRows R (u.image p))
  have hinj : (H.image f).card = H.card := by
    apply card_image_of_injOn
    intro u hu v hv he
    exact eq_of_codes hs hx (mem_powerset.mp hu) (mem_powerset.mp hv)
      (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hsub : H.image f ⊆ L.powerset ×ˢ R.powerset := by
    intro z hz
    obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_powerset.mpr (filter_subset _ _),
      mem_powerset.mpr (filter_subset _ _)⟩
  have hc := card_le_card hsub
  rw [hinj,card_product] at hc
  unfold H at hc
  rw [card_powerset,card_powerset,card_powerset,← pow_add] at hc
  have hle : (s.erase x).card ≤ L.card + R.card := by
    by_contra! hlt
    exact (not_lt.mpr hc) (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hlt)
  unfold L R at hle
  rw [card_erase_of_mem hx, card_erase_of_mem hx'] at hle
  have hc' := card_pos.mpr (show (occupiedRows s).Nonempty from ⟨x.1,hx'⟩)
  omega

end CircuitParity

theorem Circuit.doubleRows (hs : Circuit p s) : DoubleRows s ∧ DoubleRows (s.image p) := by
  have h := CircuitParity.card_bound hs
  have hr := card_image_of_injective s p.injective
  by_cases h₁ : DoubleRows s <;> by_cases h₂ : DoubleRows (s.image p)
  · exact ⟨h₁,h₂⟩
  · have := h₁.card_eq
    have h₂' := hs.1.2.card_lt h₂
    omega
  · have := h₂.card_eq
    have h₁' := hs.1.1.card_lt h₁
    omega
  · have h₁' := hs.1.1.card_lt h₁
    have h₂' := hs.1.2.card_lt h₂
    omega

theorem Circuit.even_card (hs : Circuit p s) : Even s.card := by
  exact ⟨(occupiedRows s).card, hs.doubleRows.1.card_eq.trans (two_mul _)⟩

end Virial.RandomMatching
