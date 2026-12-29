import Virial.RandomBicycleSlides
import Virial.RandomBicyclePortRow

/-! Once a vertex is fixed, a map on a connected restriction is
forced by the ordered slots. No orbit divisor remains. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle.Slide
open Inverse.Bass Inverse.Lift Explore

variable {n N t : ℕ} {F : Base 9} {C : Chart F n N} {a : Joint n}

def paint (g : Slide C) (a : Joint n) : Joint n :=
  ((a.1.1.image (stubs g.left),a.1.2.image (stubs g.left)),
    (move g.left g.right (joinData a)).2)

theorem join_paint (g : Slide C) (a : Joint n) :
    joinData (g.paint a) = move g.left g.right (joinData a) := by
  simp only [paint,joinData,move,image_union]

def world (a : Joint n) := vertices a.2 (a.1.1 ∪ a.1.2)

theorem rigid {g k : Slide C} (ht : a ∈ twoTable t critical)
    (he : g.paint a = k.paint a) (hx : ∀ x ∈ shared a, g.act x = k.act x) :
    ∀ x ∈ world a, g.act x = k.act x := by
  let s := a.1.1 ∪ a.1.2
  have hm : move g.left g.right (joinData a) = move k.left k.right (joinData a) := by
    rw [← join_paint,← join_paint,he]
  have step (i : Stub n) (hi : i ∈ s) :
      g.act (.inl i.1) = k.act (.inl i.1) ↔
      g.act (.inr (a.2 i).1) = k.act (.inr (a.2 i).1) := by
    have hg := move_apply g.left g.right (joinData a) (i := i) hi
    have hk := move_apply k.left k.right (joinData a) (i := i) hi
    have hh : stubs g.left i = stubs k.left i ↔
        stubs g.right (a.2 i) = stubs k.right (a.2 i) := by
      rw [← show _ = stubs g.right (a.2 i) from hg,← show _ = stubs k.right (a.2 i) from hk,hm]
      exact (move k.left k.right (joinData a)).2.injective.eq_iff.symm
    simpa [act,tags,stubs,Prod.ext_iff] using hh
  let w := s.filter (fun i => g.act (.inl i.1) = k.act (.inl i.1))
  have hit {z : Vertex n} {u : EdgeSet n 9} (hz : z ∈ vertices a.2 u) (hu : u ⊆ s) :
      ∃ i ∈ u, (g.act z = k.act z ↔ g.act (.inl i.1) = k.act (.inl i.1)) := by
    obtain ⟨j,hj⟩ := vertex_live hz
    refine ⟨_,hj,?_⟩
    cases z with
    | inl l => exact Iff.rfl
    | inr l =>
      have h := (step _ (hu hj)).symm
      simp only [lead,a.2.apply_symm_apply] at h
      exact h
  have hs : w ⊆ s := filter_subset _ _
  obtain ⟨_,h1,h2,_,h3,_⟩ := two_row ht
  have hW : w.Nonempty := by
    obtain ⟨v,hv⟩ := h3
    obtain ⟨i,hi,hh⟩ := hit (mem_inter.mp hv).1 (show a.1.1 ⊆ s from subset_union_left)
    exact ⟨i,mem_filter.mpr ⟨mem_union_left _ hi,hh.mp (hx _ hv)⟩⟩
  have hw : w = s := by
    by_contra hn
    have hcon := union_linked (mem_family.mp h1).1 (mem_family.mp h2).1 h3
    obtain ⟨v,hv,hu⟩ := hcon w hs hW hn
    obtain ⟨i,hi,hh⟩ := hit hv hs
    obtain ⟨j,hj,hk⟩ := hit hu sdiff_subset
    exact (mem_sdiff.mp hj).2 (mem_filter.mpr
      ⟨(mem_sdiff.mp hj).1,hk.mp (hh.mpr (mem_filter.mp hi).2)⟩)
  intro v hv
  obtain ⟨i,hi,hh⟩ := hit hv (show s ⊆ s from Subset.rfl)
  have hi' : i ∈ w := by rw [hw]; exact hi
  exact hh.mpr (mem_filter.mp hi').2

end Virial.RandomMatching.Bicycle.Slide
