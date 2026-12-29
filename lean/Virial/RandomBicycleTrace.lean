import Virial.RandomBicycleTables

/-! Marking an ordered pair in a union. A support is uniquely
recoverable from its incidences at the vertices of degree above two. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle
open Overlap

variable {n : ℕ} {p : Pairing n 9} {s t u w : EdgeSet n 9}

theorem degree_mono (p : Pairing n 9) (h : s ⊆ u) (v : Vertex n) :
    deg p s v ≤ deg p u v := by
  have := deg_diff p h v
  omega

theorem marked_vertex (h : w ⊆ u) (hd : Disjoint w (marks p u))
    {v : Vertex n} (hv : v ∈ vertices p w) : deg p u v ≤ 2 := by
  by_contra! he
  cases v with
  | inl i =>
    have hi : i ∈ occupiedRows w := by simpa [vertices] using hv
    obtain ⟨x,hx,heq⟩ := mem_image.mp hi
    apply disjoint_left.mp hd hx
    apply mem_union_left
    refine mem_filter.mpr ⟨h hx,?_⟩
    rw [heq]
    exact mem_filter.mpr ⟨image_mono _ h hi,he⟩
  | inr i =>
    have hi : i ∈ occupiedRows (w.image p) := by simpa [vertices] using hv
    obtain ⟨y,hy,heq⟩ := mem_image.mp hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    apply disjoint_left.mp hd hx
    apply mem_union_right
    refine mem_image.mpr ⟨p x,mem_filter.mpr ⟨mem_image_of_mem p (h hx),?_⟩,p.symm_apply_apply x⟩
    rw [heq]
    exact mem_filter.mpr ⟨image_mono _ (image_mono _ h) hi,he⟩

theorem support_marked (hs : Support p s) (hu : s ⊆ u) :
    ¬ Disjoint s (marks p u) := by
  intro hd
  have he : 2*s.card ≤ ∑ _v ∈ vertices p s, 2 := by
    rw [← handshake p s]
    exact sum_le_sum fun v hv => (degree_mono p hu v).trans (marked_vertex hu hd hv)
  rw [sum_const,smul_eq_mul] at he
  have := hs.size
  omega

theorem mark_mono (hs : Support p s) (ht : Support p t) (hsu : s ⊆ u) (htu : t ⊆ u)
    (he : s ∩ marks p u ⊆ t ∩ marks p u) : s ⊆ t := by
  have hd : Disjoint (s \ t) (marks p u) := by
    apply disjoint_left.mpr
    intro x hx hm
    exact (mem_sdiff.mp hx).2 (mem_inter.mp (he (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,hm⟩))).1
  have hne : s \ t ≠ s := by
    intro h
    rw [h] at hd
    exact support_marked hs hsu hd
  by_contra hn
  have hD : (s \ t).Nonempty :=
    nonempty_iff_ne_empty.mpr (mt sdiff_eq_empty_iff_subset.mp hn)
  obtain ⟨v,hv,hw⟩ := hs.connected _ sdiff_subset hD hne
  have ht' : s \ (s \ t) ⊆ t := by
    intro x hx
    exact Classical.byContradiction fun h => (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
  have h2 := deg_ge ht.closed (vertices_mono p ht' hw)
  have h3 : s \ t ⊆ u \ t := fun _ hx => mem_sdiff.mpr ⟨hsu (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have h4 := mem_vertices.mp (vertices_mono p h3 hv)
  have h5 := marked_vertex (sdiff_subset.trans hsu) hd hv
  have h6 := deg_diff p htu v
  omega

theorem marked_injective (hs : Support p s) (ht : Support p t) (hsu : s ⊆ u) (htu : t ⊆ u)
    (he : s ∩ marks p u = t ∩ marks p u) : s = t :=
  Subset.antisymm (mark_mono hs ht hsu htu he.le) (mark_mono ht hs htu hsu he.ge)

def decorations (p : Pairing n 9) (k : ℕ) (u : EdgeSet n 9) :=
  (family p k ×ˢ family p k).filter fun z => z.1 ∪ z.2 = u

theorem decoration_count (hu : ClosedRows p u) (k : ℕ) :
    (decorations p k u).card ≤ 2 ^ (12 * excess p u) := by
  let m := marks p u
  have hs (z : Pair n 9) (hz : z ∈ decorations p k u) :
      Support p z.1 ∧ Support p z.2 ∧ z.1 ⊆ u ∧ z.2 ⊆ u := by
    obtain ⟨ha,he⟩ := mem_filter.mp hz
    obtain ⟨hl,hr⟩ := mem_product.mp ha
    exact ⟨(mem_family.mp hl).1,(mem_family.mp hr).1,he ▸ subset_union_left,
      he ▸ subset_union_right⟩
  calc
    _ ≤ (m.powerset ×ˢ m.powerset).card := by
      apply card_le_card_of_injOn (fun z : Pair n 9 => (z.1 ∩ m,z.2 ∩ m))
      · exact fun _ _ => mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
          mem_powerset.mpr inter_subset_right⟩
      · intro a ha b hb he
        obtain ⟨ha₁,ha₂,ha₃,ha₄⟩ := hs a ha
        obtain ⟨hb₁,hb₂,hb₃,hb₄⟩ := hs b hb
        exact Prod.ext (marked_injective ha₁ hb₁ ha₃ hb₃ (congrArg Prod.fst he))
          (marked_injective ha₂ hb₂ ha₄ hb₄ (congrArg Prod.snd he))
    _ ≤ _ := by
      rw [card_product,card_powerset,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold m; have := marks_bound hu; omega)

end Virial.RandomMatching.Bicycle
