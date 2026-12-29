import Virial.RandomBicycleSearch

/-! A critical common part may be disconnected or have leaves. The
old endpoints of the first extension give one or two seeds which
reach the entire common part and include all its leaves. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle.Explore

variable {n t : ℕ} {p : Pairing n 9} {s u : EdgeSet n 9}

def seeds (p : Pairing n 9) (s u : EdgeSet n 9) :=
  vertices p u ∩ vertices p (s \ u)

theorem seeds_size (p : Pairing n 9) (s u : EdgeSet n 9) :
    (seeds p s u).card ≤ attaches p s u (vertices p u) := by
  calc
    _ = ∑ _v ∈ seeds p s u, 1 := by simp
    _ ≤ ∑ v ∈ seeds p s u, deg p (s \ u) v := by
      refine sum_le_sum fun v hv => ?_
      exact Nat.pos_of_ne_zero (mem_vertices.mp (mem_inter.mp hv).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => Nat.zero_le _)

theorem seeds_supported (hs : Support p s) (hu : u ⊆ s) :
    Supported p u (seeds p s u) := by
  intro w hw hn
  have he : deg p (s \ u) w = 0 := by
    by_contra hh
    exact hn (mem_inter.mpr ⟨hw,mem_vertices.mpr hh⟩)
  have := deg_ge hs.closed (vertices_mono p hu hw)
  have hh := deg_diff p hu w
  omega

theorem seeds_reached (hs : Support p s) (hu : u ⊆ s) (hne : u ≠ s) :
    Reached p u (seeds p s u) := by
  intro z hz hz'
  have hlt : z ≠ s := fun h => hne (Subset.antisymm hu (h ▸ hz))
  obtain ⟨w,hw,hv⟩ := hs.connected z (hz.trans hu) hz' hlt
  have he : s \ z ⊆ (s \ u) ∪ (u \ z) := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
    by_cases hh : i ∈ u
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hh,h2⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h1,hh⟩)
  have hm := vertices_mono p he hv
  rw [vertices_union] at hm
  exact ⟨w,hw,(mem_union.mp hm).imp_left
    (fun h => mem_inter.mpr ⟨vertices_mono p hz hw,h⟩)⟩

theorem seeds_nonempty (hs : Support p s) (hu : u ⊆ s) (hne : u ≠ s)
    (h : u.Nonempty) : (seeds p s u).Nonempty := by
  obtain ⟨w,hw,he⟩ := hs.connected u hu h hne
  exact ⟨w,mem_inter.mpr ⟨hw,he⟩⟩

theorem anchor (hs : Support p s) (hu : Support p u) (hc : critical p (s,u)) :
    let a := s ∩ u
    let D := seeds p s a
    a.card = (vertices p a).card ∧ D.Nonempty ∧ D.card ≤ 2 ∧
      Supported p a D ∧ Reached p a D := by
  obtain ⟨hv,hb⟩ := critical_attachments hs hu hc
  obtain ⟨hne,hm,he⟩ := hc
  change (s ∪ u).card = (vertices p (s ∪ u)).card + 2 at he
  change (vertices p s ∩ vertices p u).Nonempty at hm
  have hsize : (s ∩ u).card = (vertices p (s ∩ u)).card := by
    rw [hv]
    have := union_size hs hu
    omega
  have hlt : s ∩ u ≠ s := by
    intro he'
    rw [he'] at hsize
    have := hs.size
    omega
  have h0 : (s ∩ u).Nonempty := card_pos.mp (by rw [hsize,hv]; exact card_pos.mpr hm)
  refine ⟨hsize,seeds_nonempty hs inter_subset_left hlt h0,
    (seeds_size _ _ _).trans ?_,seeds_supported hs inter_subset_left,
    seeds_reached hs inter_subset_left hlt⟩
  rw [hv]
  rcases hb with h|h <;> rw [h.1] <;> decide

end Virial.RandomMatching.Bicycle.Explore
