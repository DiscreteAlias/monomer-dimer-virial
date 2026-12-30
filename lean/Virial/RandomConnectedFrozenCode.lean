import Virial.RandomConnectedPorts
import Virial.RandomSimpleCyclesParity
import Virial.RandomConnectedEstimate

/-!
# Bounding wholly frozen circuits by bits on a feedback set
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

open CircuitParity
variable {n r j d : ℕ} {p q w : Pairing n r} {s t U D : EdgeSet n r}

def breaks (p : Pairing n r) (U D : EdgeSet n r) :=
  ∀ t ⊆ U, ClosedRows p t → Disjoint t D → t = ∅

def coded (p : Pairing n r) (U : EdgeSet n r) (d : ℕ) :=
  ∃ D, D.card ≤ d ∧ breaks p U D

theorem double_even (hs : DoubleRows s) : parityRows univ s = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  have hc := (mem_filter.mp hi).2
  have hd := hs i
  omega

theorem delta_closed (hs : Circuit p s) (ht : Circuit p t) :
    ClosedRows p (edgeXor s t) := by
  have he {a b : EdgeSet n r} (ha : DoubleRows a) (hb : DoubleRows b) :
      Eligible (edgeXor a b) :=
    eligible_of_even _ fun i _ => delta_row _ _ ((double_even ha).trans (double_even hb).symm)
      (mem_univ i)
  refine ⟨he hs.doubleRows.1 ht.doubleRows.1,?_⟩
  rw [image_delta]
  exact he hs.doubleRows.2 ht.doubleRows.2

theorem code_unique (h : breaks p U D) (hs : Circuit p s) (ht : Circuit p t)
    (hs' : s ⊆ U) (ht' : t ⊆ U) (he : s ∩ D = t ∩ D) : s = t := by
  have hd : Disjoint (edgeXor s t) D := by
    refine disjoint_left.mpr fun i hi hD => ?_
    have hh : i ∈ s ∩ D ↔ i ∈ t ∩ D := by rw [he]
    simp only [edgeXor,mem_sdiff,mem_union,mem_inter] at hi hh
    tauto
  have hz := h _ (delta_subset hs' ht') (delta_closed hs ht) hd
  ext i
  have hx : i ∉ edgeXor s t := by simp [hz]
  simp only [edgeXor,mem_sdiff,mem_union,mem_inter] at hx
  tauto

theorem frozen_count (h : coded p U d) (j : ℕ) :
    ((circuits p j).filter fun s => s ⊆ U).card ≤ 2^d := by
  obtain ⟨D,hd,hb⟩ := h
  refine le_trans (b := D.powerset.card) ?_ ?_
  · apply card_le_card_of_injOn (fun s => s ∩ D)
    · exact fun s _ => mem_powerset.mpr inter_subset_right
    intro s hs t ht he
    obtain ⟨hs,hs'⟩ := mem_filter.mp hs
    obtain ⟨ht,ht'⟩ := mem_filter.mp ht
    exact code_unique hb (mem_circuits.mp hs).2 (mem_circuits.mp ht).2 hs' ht' he
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) hd

theorem coded_mono (h : coded p U d) {k : ℕ} (hd : d ≤ k) : coded p U k :=
  h.imp fun _ hh => ⟨hh.1.trans hd,hh.2⟩

theorem coded_hit (h : coded p U d) (x : Stub n r) : coded p (insert x U) (d+1) := by
  obtain ⟨D,hd,hb⟩ := h
  refine ⟨insert x D,(card_insert_le _ _).trans (Nat.add_le_add_right hd 1),?_⟩
  intro t ht hc he
  have hx : x ∉ t := fun hx => disjoint_left.mp he hx (mem_insert_self ..)
  exact hb t (fun y hy => (mem_insert.mp (ht hy)).resolve_left fun he => hx (he ▸ hy))
    hc (he.mono_right (subset_insert _ _))


theorem no_leaf (ht : Eligible t) {x : Stub n r} (hx : x ∈ t)
    (hu : ∀ y ∈ t, y.1 = x.1 → y = x) : False := by
  have he : t.filter (fun y => y.1 = x.1) = {x} := by
    ext y
    simp only [mem_filter,mem_singleton]
    exact ⟨fun h => hu y h.1 h.2,by rintro rfl; exact ⟨hx,rfl⟩⟩
  exact ht _ (by rw [he,card_singleton])

theorem coded_leaf (h : coded p U d) (x : Stub n r)
    (hf : x.1 ∉ usedRows U ∨ (p x).1 ∉ usedRows (U.image p)) :
    coded p (insert x U) d := by
  obtain ⟨D,hd,hb⟩ := h
  refine ⟨D,hd,?_⟩
  intro t ht hc he
  have hx : x ∉ t := by
    intro hx
    rcases hf with hl|hr
    · apply no_leaf hc.1 hx
      intro y hy hxy
      exact (mem_insert.mp (ht hy)).resolve_right fun h => hl (mem_image.mpr ⟨y,h,hxy⟩)
    · apply no_leaf hc.2 (mem_image_of_mem p hx)
      intro y hy hxy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      rcases mem_insert.mp (ht hz) with rfl|hz'
      · rfl
      exact (hr (mem_image.mpr ⟨_,mem_image_of_mem p hz',hxy⟩)).elim
  exact hb _ (fun y hy => (mem_insert.mp (ht hy)).resolve_left fun hz => hx (hz ▸ hy)) hc he

theorem coded_local (h : coded p U d) (he : ∀ x ∈ U, q x = p x) : coded q U d := by
  obtain ⟨D,hd,hb⟩ := h
  refine ⟨D,hd,?_⟩
  intro t ht hc hD
  have he' : t.image q = t.image p := image_congr (fun i hi => he i (ht hi))
  exact hb t ht ⟨hc.1,he' ▸ hc.2⟩ hD

end Window
end Virial.RandomMatching.Connected
