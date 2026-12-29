import Virial.RandomBicycleCycles

/-!
# Every excess-one support has at least two circuits

Peel a pendant edge from a minimum nonempty subgraph whose edge count
is at least its vertex count. Minimality rules this out. One can
restart after deleting any prescribed edge of the original support.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle

variable {n d : ℕ} {p : Pairing n d} {s u : EdgeSet n d}

theorem at_least_two (p : Pairing n d) (h : s.Nonempty) : 2 ≤ (vertices p s).card := by
  obtain ⟨a,ha⟩ := h
  have hl : a.1 ∈ occupiedRows s := mem_image.mpr ⟨a,ha,rfl⟩
  have hr : (p a).1 ∈ occupiedRows (s.image p) := mem_image.mpr
    ⟨p a,mem_image_of_mem _ ha,rfl⟩
  have h1 := card_pos.mpr (show (occupiedRows s).Nonempty from ⟨_,hl⟩)
  have h2 := card_pos.mpr (show (occupiedRows (s.image p)).Nonempty from ⟨_,hr⟩)
  rw [vertices_card]
  omega

theorem incident_edge {x : Vertex n} (hx : x ∈ vertices p s) :
    ∃ a ∈ s, x ∈ vertices p {a} := by
  cases x with
  | inl i =>
    have h : i ∈ occupiedRows s := by simpa [vertices] using hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact ⟨a,ha,by simp [vertices,occupiedRows]⟩
  | inr i =>
    have h : i ∈ occupiedRows (s.image p) := by simpa [vertices] using hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact ⟨a,ha,by simp [vertices,occupiedRows]⟩

theorem find_cycle (hne : s.Nonempty) (he : (vertices p s).card ≤ s.card) :
    (inside p s).Nonempty := by
  let F := s.powerset.filter fun t => t.Nonempty ∧ (vertices p t).card ≤ t.card
  have hF : s ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hne,he⟩
  obtain ⟨u,hu,hm⟩ := exists_min_image F card ⟨s,hF⟩
  obtain ⟨hs,hun,hue⟩ := mem_filter.mp hu
  have hus := mem_powerset.mp hs
  have hdeg (v : Vertex n) : deg p u v ≠ 1 := by
    intro hv
    obtain ⟨a,ha,hav⟩ := incident_edge (p := p) (s := u) (x := v)
      (mem_vertices.mpr (by omega))
    have has : ({a} : EdgeSet n d) ⊆ u := singleton_subset_iff.mpr ha
    have h0 := deg_diff p has v
    have h1 := mem_vertices.mp hav
    have hn : v ∉ vertices p (u \ {a}) := fun h => mem_vertices.mp h (by omega)
    have hsub := vertices_mono p (show u \ {a} ⊆ u from sdiff_subset)
    have hlt : (vertices p (u \ {a})).card < (vertices p u).card := by
      refine card_lt_card ⟨hsub,fun h => hn (h ?_)⟩
      exact mem_vertices.mpr (by omega)
    have h2 := card_sdiff_add_card_eq_card has
    rw [card_singleton] at h2
    have h3 := at_least_two p hun
    have h4 := hm (u \ {a}) (mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans hus),
      card_pos.mp (by omega),by omega⟩)
    omega
  have hc : ClosedRows p u := ⟨fun i => hdeg (.inl i),fun i => hdeg (.inr i)⟩
  let G := u.powerset.filter fun t => ClosedRows p t ∧ t.Nonempty
  have hG : u ∈ G := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hc,hun⟩
  obtain ⟨c,hc',hm'⟩ := exists_min_image G card ⟨u,hG⟩
  obtain ⟨hc1,hc2,hc3⟩ := mem_filter.mp hc'
  have hcu := mem_powerset.mp hc1
  refine ⟨c,mem_inside.mpr ⟨hcu.trans hus,hc2,hc3,?_⟩⟩
  intro t ht ht' htn
  exact eq_of_subset_of_card_le ht (hm' t
    (mem_filter.mpr ⟨mem_powerset.mpr (ht.trans hcu),ht',htn⟩))

theorem cycle_avoids (hs : Support p s) {a : Fin n × Fin d} (ha : a ∈ s) :
    ∃ c ∈ inside p s, a ∉ c := by
  have has : ({a} : EdgeSet n d) ⊆ s := singleton_subset_iff.mpr ha
  have h := card_sdiff_add_card_eq_card has
  rw [card_singleton,hs.size] at h
  have h2 := at_least_two p (show s.Nonempty from ⟨a,ha⟩)
  have he := card_le_card (vertices_mono p (show s \ {a} ⊆ s from sdiff_subset))
  obtain ⟨c,hc⟩ := find_cycle (p := p) (s := s \ {a}) (card_pos.mp (by omega)) (by omega)
  obtain ⟨hcs,hc'⟩ := mem_inside.mp hc
  exact ⟨c,mem_inside.mpr ⟨hcs.trans sdiff_subset,hc'⟩,
    fun hx => (mem_sdiff.mp (hcs hx)).2 (mem_singleton_self _)⟩

theorem two_cycles (hs : Support p s) : 2 ≤ (inside p s).card := by
  have h := hs.size
  obtain ⟨c,hc⟩ := find_cycle (p := p) (s := s) (card_pos.mp (by omega)) (by omega)
  obtain ⟨a,ha⟩ := (mem_inside.mp hc).2.2.1
  obtain ⟨b,hb,hba⟩ := cycle_avoids hs ((mem_inside.mp hc).1 ha)
  have hne : c ≠ b := by intro h; exact hba (h ▸ ha)
  have hsub : ({c,b} : Finset (EdgeSet n d)) ⊆ inside p s := by
    intro x hx
    rcases mem_insert.mp hx with h|h
    · exact h.symm ▸ hc
    · exact (mem_singleton.mp h).symm ▸ hb
  simpa [hne] using card_le_card hsub

end Virial.RandomMatching.Bicycle
