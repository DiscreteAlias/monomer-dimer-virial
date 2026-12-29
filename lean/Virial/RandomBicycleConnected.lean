import Virial.RandomBicycleTrace

/-! Every nondiagonal union charged to the two overlap terms is
connected. In particular there is no cost for isolated cycle components. -/
noncomputable section
open Finset
namespace Virial.RandomMatching.Bicycle

variable {n : ℕ} {s u w : EdgeSet n 9} {p : Pairing n 9}

def linked (p : Pairing n 9) (s : EdgeSet n 9) :=
  ∀ w ⊆ s, w.Nonempty → w ≠ s →
    ∃ v ∈ vertices p w, v ∈ vertices p (s \ w)

theorem no_cut (h : Support p s) (hu : s ⊆ u)
    (hd : Disjoint (vertices p w) (vertices p (u \ w))) : s ⊆ w ∨ s ⊆ u \ w := by
  by_cases he : s ∩ w = s
  · exact Or.inl (he ▸ (inter_subset_right : s ∩ w ⊆ w))
  right
  by_cases h0 : (s ∩ w).Nonempty
  · obtain ⟨v,hv,hv'⟩ := h.connected _ inter_subset_left h0 he
    have hs : s \ (s ∩ w) ⊆ u \ w := by
      intro x hx
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨hu h1,fun h3 => h2 (mem_inter.mpr ⟨h1,h3⟩)⟩
    exact False.elim (disjoint_left.mp hd (vertices_mono p inter_subset_right hv)
      (vertices_mono p hs hv'))
  · exact fun x hx => mem_sdiff.mpr ⟨hu hx,fun hh => h0 ⟨x,mem_inter.mpr ⟨hx,hh⟩⟩⟩

theorem union_linked (hs : Support p s) (hu : Support p u)
    (hm : (vertices p s ∩ vertices p u).Nonempty) : linked p (s ∪ u) := by
  intro w hw hw' he
  obtain ⟨v,hv⟩ := hm
  obtain ⟨hl,hr⟩ := mem_inter.mp hv
  by_contra! hn
  have hd : Disjoint (vertices p w) (vertices p ((s ∪ u) \ w)) :=
    disjoint_left.mpr fun _ hx => hn _ hx
  rcases no_cut hs subset_union_left hd with h|h <;>
    rcases no_cut hu subset_union_right hd with k|k
  · exact he (Subset.antisymm hw (union_subset h k))
  · exact disjoint_left.mp hd (vertices_mono p h hl) (vertices_mono p k hr)
  · exact disjoint_left.mp hd (vertices_mono p k hr) (vertices_mono p h hl)
  · obtain ⟨x,hx⟩ := hw'
    exact (mem_sdiff.mp (union_subset h k (hw hx))).2 hx

theorem high_meet (hs : Support p s) (hu : Support p u) (hh : high p (s,u)) :
    (vertices p s ∩ vertices p u).Nonempty := by
  have := union_size hs hu
  change (vertices p (s ∪ u)).card + 3 ≤ (s ∪ u).card at hh
  exact card_pos.mp (by omega)

end Virial.RandomMatching.Bicycle
