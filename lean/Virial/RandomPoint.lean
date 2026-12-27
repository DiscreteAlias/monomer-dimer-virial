import Virial.RandomCircuit

/-!
# Removing one circuit from a union of bounded size
-/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching

variable {n r m d t k : ℕ} {p : Pairing n r} {s u : EdgeSet n r}

/-- All eligible unions through the stated cutoff consist of double rows. -/
def Clean (p : Pairing n r) (m : ℕ) : Prop :=
  ∀ e, e ≤ m → exceptionalPairs p e = ∅

theorem Clean.double (h : Clean p m) (hs : ClosedRows p s) (hc : s.card ≤ m) :
    DoubleRows s ∧ DoubleRows (s.image p) := by
  have he : s ∈ eligiblePairs p s.card := mem_eligiblePairs.mpr ⟨rfl,hs⟩
  have hd : s ∈ doublePairs p s.card := by
    by_contra hn
    have hx : s ∈ exceptionalPairs p s.card := mem_sdiff.mpr ⟨he,hn⟩
    rw [h _ hc] at hx
    exact notMem_empty _ hx
  exact (mem_doublePairs.mp hd).2

theorem Clean.subset (h : Clean p m) (hs : Circuit p s) (hu : ClosedRows p u)
    (hc : (s ∪ u).card ≤ m) (hi : ¬ Disjoint s u) : s ⊆ u :=
  (hs.dichotomy hu (h.double (hs.1.union hu) hc)).resolve_left hi

theorem Clean.circuit_eq (h : Clean p m) (hs : Circuit p s) (hu : Circuit p u)
    (hc : (s ∪ u).card ≤ m) (hi : ¬ Disjoint s u) : s = u :=
  hu.2.2 s (h.subset hs hu.1 hc hi) hs.1 hs.2.1

namespace Point

def meeting (F G : Finset (EdgeSet n r)) : Finset (EdgeSet n r × EdgeSet n r) :=
  (F ×ˢ G).filter (fun v => ¬ Disjoint v.1 v.2)

theorem mem_meeting {F G : Finset (EdgeSet n r)} {v : EdgeSet n r × EdgeSet n r} :
    v ∈ meeting F G ↔ v.1 ∈ F ∧ v.2 ∈ G ∧ ¬ Disjoint v.1 v.2 := by
  rw [meeting,mem_filter,mem_product,and_assoc]

theorem product (F G : Finset (EdgeSet n r)) :
    (F.card:ℝ) * G.card = apart F G + (meeting F G).card := by
  rw [← Nat.cast_mul, ← card_product, apart, meeting, ← Nat.cast_add]
  congr 1
  rw [card_filter_add_card_filter_not]

theorem restore (h : s ⊆ u) : s ∪ (u \ s) = u := by
  ext x
  rw [mem_union,mem_sdiff]
  by_cases hx : x ∈ s
  · exact iff_of_true (Or.inl hx) (h hx)
  · simp [hx]

theorem remove (h : Disjoint s u) : (s ∪ u) \ s = u := by
  ext x
  rw [mem_sdiff,mem_union]
  exact ⟨fun hx => hx.1.resolve_left hx.2,
    fun hx => ⟨Or.inr hx,fun hs => disjoint_left.mp h hs hx⟩⟩

theorem disjoint_remove (s u : EdgeSet n r) : Disjoint s (u \ s) :=
  disjoint_left.mpr fun _ hx hu => (mem_sdiff.mp hu).2 hx

theorem meeting_subset (h : Clean p (d+t))
    {v : EdgeSet n r × EdgeSet n r}
    (hv : v ∈ meeting (circuits p d) (eligiblePairs p t)) : v.1 ⊆ v.2 := by
  obtain ⟨hs,hu,hi⟩ := mem_meeting.mp hv
  obtain ⟨hd,hs⟩ := mem_circuits.mp hs
  obtain ⟨ht,hu⟩ := mem_eligiblePairs.mp hu
  exact h.subset hs hu ((card_union_le _ _).trans_eq (by rw [hd,ht])) hi

theorem meeting_count (h : Clean p (d+t)) (hdt : d ≤ t) :
    (meeting (circuits p d) (eligiblePairs p t)).card =
      (((circuits p d) ×ˢ (eligiblePairs p (t-d))).filter
        (fun v => Disjoint v.1 v.2)).card := by
  refine card_bij (fun v _ => (v.1,v.2 \ v.1)) ?_ ?_ ?_
  · intro v hv
    have hsub := meeting_subset h hv
    obtain ⟨hs,hu,_⟩ := mem_meeting.mp hv
    obtain ⟨hd,hc⟩ := mem_circuits.mp hs
    obtain ⟨ht,hu⟩ := mem_eligiblePairs.mp hu
    have hb := h.double (s := v.2) hu (by omega)
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hs,mem_eligiblePairs.mpr ⟨?_,
      ClosedRows.sdiff hsub hc.1 hb⟩⟩,disjoint_remove _ _⟩
    change (v.2 \ v.1).card = t - d
    rw [card_sdiff_of_subset hsub,ht,hd]
  · intro v hv w hw he
    have he' := congrArg (fun z : EdgeSet n r × EdgeSet n r => (z.1, z.1 ∪ z.2)) he
    change (v.1,v.1 ∪ (v.2 \ v.1)) = (w.1,w.1 ∪ (w.2 \ w.1)) at he'
    rw [restore (meeting_subset h hv),restore (meeting_subset h hw)] at he'
    exact he'
  · rintro ⟨s,u⟩ hv
    obtain ⟨hv,hi⟩ := mem_filter.mp hv
    change Disjoint s u at hi
    obtain ⟨hs,hu⟩ := mem_product.mp hv
    obtain ⟨hd,hc⟩ := mem_circuits.mp hs
    obtain ⟨ht,hu⟩ := mem_eligiblePairs.mp hu
    change s.card = d at hd
    change u.card = t-d at ht
    refine ⟨(s,s ∪ u),mem_meeting.mpr ⟨hs,mem_eligiblePairs.mpr ⟨?_,
      hc.1.union hu⟩,?_⟩,?_⟩
    · change (s ∪ u).card = t
      rw [card_union_of_disjoint hi]
      omega
    · obtain ⟨x,hx⟩ := hc.2.1
      exact fun h' => disjoint_left.mp h' hx (mem_union.mpr (Or.inl hx))
    · exact Prod.ext rfl (remove hi)

theorem meeting_diag (h : Clean p (2*d)) :
    (meeting (circuits p d) (circuits p d)).card = (circuits p d).card := by
  have he (v) (hv : v ∈ meeting (circuits p d) (circuits p d)) : v.1 = v.2 := by
    obtain ⟨hs,hu,hi⟩ := mem_meeting.mp hv
    obtain ⟨hd,hs⟩ := mem_circuits.mp hs
    obtain ⟨ht,hu⟩ := mem_circuits.mp hu
    exact h.circuit_eq hs hu ((card_union_le _ _).trans_eq (by rw [hd,ht,two_mul])) hi
  refine card_bij (fun v _ => v.1) ?_ ?_ ?_
  · exact fun _ hv => (mem_meeting.mp hv).1
  · intro v hv w hw h'
    exact Prod.ext h' ((he v hv).symm.trans (h'.trans (he w hw)))
  · intro s hs
    obtain ⟨x,hx⟩ := (mem_circuits.mp hs).2.2.1
    exact ⟨(s,s),mem_meeting.mpr ⟨hs,hs,fun h' => disjoint_left.mp h' hx hx⟩,rfl⟩

end Point

theorem pointed_square (h : Clean p (2*d)) :
    (circuitCount p d)^2 = circuitCount p d + apart (circuits p d) (circuits p d) := by
  rw [sq,circuitCount,Point.product,Point.meeting_diag h,add_comm]

theorem pointed_split (h : Clean p (d+t)) (_hd : 0 < d) :
    circuitCount p d * (eligiblePairs p t).card =
      apart (circuits p d) (eligiblePairs p t) +
        if d ≤ t then apart (circuits p d) (eligiblePairs p (t-d)) else 0 := by
  rw [circuitCount,Point.product]
  by_cases hdt : d ≤ t
  · rw [if_pos hdt,Point.meeting_count h hdt,apart,apart]
  · have he : Point.meeting (circuits p d) (eligiblePairs p t) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      have hle := card_le_card (Point.meeting_subset h hv)
      obtain ⟨hs,hu,_⟩ := Point.mem_meeting.mp hv
      rw [(mem_circuits.mp hs).1,(mem_eligiblePairs.mp hu).1] at hle
      exact hdt hle
    rw [he,card_empty,Nat.cast_zero,if_neg hdt]

end Virial.RandomMatching
