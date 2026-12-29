import Virial.RandomBicyclePairs

/-!
# Splitting an extension at old and branching vertices

Take the atoms of the condition that the two edges at an interior
vertex travel together. This works without choosing an orientation
or forbidding parallel edges. A nonempty part needs at least one
more edge than its interior vertex count. Thus the budget bounds
the number of atoms, even if the shared support is disconnected.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle

variable {n d : ℕ} {p : Pairing n d} {s u a b : EdgeSet n d} {W : Finset (Vertex n)}

def interior (p : Pairing n d) (s : EdgeSet n d) (W : Finset (Vertex n)) :=
  (vertices p s \ W).filter fun x => deg p s x = 2

def Whole (p : Pairing n d) (s : EdgeSet n d) (W : Finset (Vertex n)) (a : EdgeSet n d) :=
  ∀ x ∈ interior p s W, x ∈ vertices p a → x ∉ vertices p (s \ a)

def innerSet (p : Pairing n d) (s : EdgeSet n d) (W : Finset (Vertex n)) (a : EdgeSet n d) :=
  interior p s W ∩ vertices p a

theorem Whole.inter (ha : Whole p s W a) (hb : Whole p s W b) :
    Whole p s W (a ∩ b) := by
  intro x hx hv
  have he : s \ (a ∩ b) = (s \ a) ∪ (s \ b) := by ext i; simp only [mem_sdiff,mem_inter,mem_union]; tauto
  rw [he,vertices_union,mem_union]
  exact not_or.mpr ⟨ha x hx (vertices_mono p inter_subset_left hv),
    hb x hx (vertices_mono p inter_subset_right hv)⟩

theorem Whole.diff (ha : Whole p s W a) (hb : Whole p s W b) (has : a ⊆ s) :
    Whole p s W (a \ b) := by
  intro x hx hv
  have hx' : x ∉ vertices p b := fun h =>
    hb x hx h (vertices_mono p (show a \ b ⊆ s \ b from fun _ h => mem_sdiff.mpr ⟨has (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩) hv)
  have he : s \ (a \ b) ⊆ (s \ a) ∪ b := by
    intro i hi
    simp only [mem_sdiff,mem_union] at hi ⊢
    tauto
  intro h
  have hm := vertices_mono p he h
  rw [vertices_union,mem_union] at hm
  exact ha x hx (vertices_mono p sdiff_subset hv) (hm.resolve_right hx')

theorem whole_fresh (hu : vertices p u ⊆ W) : Whole p s W (s \ u) := by
  intro x hx _ hv
  have he : s \ (s \ u) ⊆ u := by
    intro i hi
    simp only [mem_sdiff] at hi
    tauto
  exact (mem_sdiff.mp (mem_filter.mp hx).1).2 (hu (vertices_mono p he hv))

theorem whole_cycle (hc : a ∈ inside p s) (W : Finset (Vertex n)) : Whole p s W a := by
  obtain ⟨has,hc'⟩ := mem_inside.mp hc
  intro x hx ha hv
  have h := deg_diff p has x
  have h' := (mem_filter.mp hx).2
  have h'' := circuit_deg hc' ha
  exact mem_vertices.mp hv (by omega)

theorem Whole.split (hb : Whole p s W b) (has : a ⊆ s) (hba : b ⊆ a) :
    (innerSet p s W (a \ b)).card + (innerSet p s W b).card = (innerSet p s W a).card := by
  have he : innerSet p s W (a \ b) = innerSet p s W a \ innerSet p s W b := by
    ext x
    simp only [innerSet,mem_sdiff,mem_inter]
    constructor
    · rintro ⟨hx,hv⟩
      exact ⟨⟨hx,vertices_mono p sdiff_subset hv⟩,fun h =>
        hb x hx h.2 (vertices_mono p (show a \ b ⊆ s \ b from fun _ h => mem_sdiff.mpr ⟨has (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩) hv)⟩
    · rintro ⟨⟨hx,hv⟩,hn⟩
      rw [← sdiff_union_of_subset hba,vertices_union,mem_union] at hv
      exact ⟨hx,hv.resolve_right fun h => hn ⟨hx,h⟩⟩
  rw [he]
  exact card_sdiff_add_card_eq_card (inter_subset_inter Subset.rfl (vertices_mono p hba))

theorem Whole.lower (ha : Whole p s W a) (hs : Support p s) (has : a ⊆ s)
    (han : a.Nonempty) (hne : a ≠ s) :
    (innerSet p s W a).card + 1 ≤ a.card := by
  obtain ⟨x,hx,hx'⟩ := hs.connected a has han hne
  have he : ∑ v ∈ innerSet p s W a, deg p a v = (innerSet p s W a).card * 2 := by
    have he' : ∀ v ∈ innerSet p s W a, deg p a v = 2 := by
      intro v hv
      obtain ⟨hi,hv'⟩ := mem_inter.mp hv
      have hz : deg p (s \ a) v = 0 := by
        by_contra hn
        exact ha v hi hv' (mem_vertices.mpr hn)
      have h := deg_diff p has v
      rw [hz,zero_add] at h
      exact h.trans (mem_filter.mp hi).2
    rw [sum_congr rfl he',sum_const,nsmul_eq_mul,Nat.cast_id]
  have hm : x ∈ vertices p a \ innerSet p s W a :=
    mem_sdiff.mpr ⟨hx,fun h => ha x (mem_inter.mp h).1 hx hx'⟩
  have hp := (Nat.pos_of_ne_zero (mem_vertices.mp hx)).trans_le
    (single_le_sum (f := deg p a) (fun _ _ => Nat.zero_le _) hm)
  have h := sum_sdiff (show innerSet p s W a ⊆ vertices p a from inter_subset_right) (f := deg p a)
  rw [handshake,he] at h
  omega

structure Chain (p : Pairing n d) (s : EdgeSet n d) (W : Finset (Vertex n))
    (a : EdgeSet n d) : Prop where
  nonempty : a.Nonempty
  whole : Whole p s W a
  minimal : ∀ b ⊆ a, Whole p s W b → b.Nonempty → b = a

theorem tight_chain (hs : Support p s) (has : a ⊆ s) (ha : Whole p s W a)
    (han : a.Nonempty) (he : a.card ≤ (innerSet p s W a).card + 1) :
    Chain p s W a := by
  refine ⟨han,ha,?_⟩
  intro b hba hb hbn
  by_contra hne
  have hp : (a \ b).Nonempty := by
    by_contra hn
    apply hne
    refine Subset.antisymm hba fun i hi => ?_
    by_contra h
    exact hn ⟨i,mem_sdiff.mpr ⟨hi,h⟩⟩
  have hbs : b ≠ s := fun h => hne (Subset.antisymm hba (has.trans (show s ⊆ b by rw [h])))
  have hds : a \ b ≠ s := by
    obtain ⟨i,hi⟩ := hbn
    intro h
    have hi' : i ∈ a \ b := by rw [h]; exact has (hba hi)
    exact (mem_sdiff.mp hi').2 hi
  have h1 := hb.lower hs (hba.trans has) hbn hbs
  have h2 := (ha.diff hb has).lower hs (sdiff_subset.trans has) hp hds
  have h3 := hb.split has hba
  have h4 := card_sdiff_add_card_eq_card hba
  omega

theorem split_chains (hs : Support p s) (has : a ⊆ s) (ha : Whole p s W a)
    (han : a.Nonempty) (he : a.card ≤ (innerSet p s W a).card + 2) :
    ∃ b c, a = b ∪ c ∧ Disjoint b c ∧ Chain p s W b ∧ (c = ∅ ∨ Chain p s W c) := by
  by_cases h : ∀ b ⊆ a, Whole p s W b → b.Nonempty → b = a
  · exact ⟨a,∅,by simp,by simp,⟨han,ha,h⟩,Or.inl rfl⟩
  push_neg at h
  obtain ⟨b,hba,hb,hbn,hne⟩ := h
  have hp : (a \ b).Nonempty := by
    by_contra hn
    apply hne
    refine Subset.antisymm hba fun i hi => ?_
    by_contra h
    exact hn ⟨i,mem_sdiff.mpr ⟨hi,h⟩⟩
  have hbs : b ≠ s := fun h => hne (Subset.antisymm hba (has.trans (show s ⊆ b by rw [h])))
  have hds : a \ b ≠ s := by
    obtain ⟨i,hi⟩ := hbn
    intro h
    have hi' : i ∈ a \ b := by rw [h]; exact has (hba hi)
    exact (mem_sdiff.mp hi').2 hi
  have h1 := hb.lower hs (hba.trans has) hbn hbs
  have h2 := (ha.diff hb has).lower hs (sdiff_subset.trans has) hp hds
  have h3 := hb.split has hba
  have h4 := card_sdiff_add_card_eq_card hba
  exact ⟨a \ b,b,(sdiff_union_of_subset hba).symm,disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2),
    tight_chain hs (sdiff_subset.trans has) (ha.diff hb has) hp (by omega),
    Or.inr (tight_chain hs (hba.trans has) hb hbn (by omega))⟩

end Virial.RandomMatching.Bicycle
