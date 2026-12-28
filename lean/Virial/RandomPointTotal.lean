import Virial.RandomPoint

/-!
# Count a union equipped with one distinguished edge

On a clean pairing that edge lies on a unique circuit. Removing the
circuit leaves a disjoint eligible remainder.
-/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching
namespace Point

variable {n r k : ℕ} {p : Pairing n r}

section Flags

variable {α β : Type*} [Fintype α] [Fintype β]

def flags (F : Finset α) (g : α → Finset β) : Finset (α × β) :=
  univ.filter fun v => v.1 ∈ F ∧ v.2 ∈ g v.1

theorem mem_flags {F : Finset α} {g : α → Finset β} {v : α × β} :
    v ∈ flags F g ↔ v.1 ∈ F ∧ v.2 ∈ g v.1 := by simp [flags]

theorem card_flags [DecidableEq α] (F : Finset α) (g : α → Finset β) (m : ℕ)
    (h : ∀ x ∈ F, (g x).card = m) :
    (flags F g).card = m * F.card := by
  have he : (flags F g).filter (fun v => v.1 ∈ F) = flags F g :=
    filter_eq_self.mpr fun _ hv => (mem_flags.mp hv).1
  calc
    _ = ∑ x ∈ F, ((flags F g).filter (fun v => v.1 = x)).card := by
      conv => lhs; rw [← he]
      rw [← sum_card_fiberwise_eq_card_filter]
    _ = ∑ _x ∈ F, m := by
      refine sum_congr rfl fun x hx => ?_
      rw [← h x hx]
      refine card_bij (fun v _ => v.2) ?_ ?_ ?_
      · intro v hv
        obtain ⟨hv,hx'⟩ := mem_filter.mp hv
        change v.2 ∈ g x
        rw [← hx']
        exact (mem_flags.mp hv).2
      · intro u hu v hv he'
        exact Prod.ext ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) he'
      · intro y hy
        exact ⟨(x,y),mem_filter.mpr ⟨mem_flags.mpr ⟨hx,hy⟩,rfl⟩,rfl⟩
    _ = _ := by simp [Nat.mul_comm]

end Flags

def cuts (p : Pairing n r) (k : ℕ) : Finset (EdgeSet n r × EdgeSet n r) :=
  univ.filter fun v => Circuit p v.1 ∧ ClosedRows p v.2 ∧
    Disjoint v.1 v.2 ∧ v.1.card + v.2.card = k

theorem mem_cuts {v : EdgeSet n r × EdgeSet n r} :
    v ∈ cuts p k ↔ Circuit p v.1 ∧ ClosedRows p v.2 ∧
      Disjoint v.1 v.2 ∧ v.1.card + v.2.card = k := by simp [cuts]

theorem count_cuts (p : Pairing n r) (k : ℕ) :
    ((flags (cuts p k) Prod.fst).card : ℝ) =
      ∑ i ∈ range k, (i+1:ℝ) * apart (circuits p (i+1)) (eligiblePairs p (k-(i+1))) := by
  let Q := flags (cuts p k) Prod.fst
  let len (v : (EdgeSet n r × EdgeSet n r) × (Fin n × Fin r)) := v.1.1.card - 1
  have he : Q.filter (fun v => len v ∈ range k) = Q := by
    refine filter_eq_self.mpr fun v hv => ?_
    obtain ⟨hv,hx⟩ := mem_flags.mp hv
    obtain ⟨_,_,_,hk⟩ := mem_cuts.mp hv
    have hp : 0 < v.1.1.card := card_pos.mpr ⟨_,hx⟩
    rw [mem_range]
    unfold len
    omega
  have hc : Q.card = ∑ i ∈ range k, (Q.filter (fun v => len v = i)).card := by
    rw [sum_card_fiberwise_eq_card_filter,he]
  change (Q.card:ℝ) = _
  rw [hc,Nat.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  have hik := mem_range.mp hi
  let H := ((circuits p (i+1)) ×ˢ (eligiblePairs p (k-(i+1)))).filter
    (fun v => Disjoint v.1 v.2)
  have hH (v) : v ∈ H ↔
      (v.1.card = i+1 ∧ Circuit p v.1) ∧
      (v.2.card = k-(i+1) ∧ ClosedRows p v.2) ∧ Disjoint v.1 v.2 := by
    unfold H ClosedRows
    rw [mem_filter,mem_product,mem_circuits,mem_eligiblePairs,and_assoc]
  have eq : Q.filter (fun v => len v = i) = flags H Prod.fst := by
    ext v
    rw [mem_filter]
    simp only [Q, mem_flags, mem_cuts, hH, len]
    constructor
    · rintro ⟨⟨⟨hs,hu,hd,hk⟩,hx⟩,hi'⟩
      have hp : 0 < v.1.1.card := card_pos.mpr ⟨_,hx⟩
      exact ⟨⟨⟨by omega,hs⟩,⟨by omega,hu⟩,hd⟩,hx⟩
    · rintro ⟨⟨⟨hi',hs⟩,⟨ht,hu⟩,hd⟩,hx⟩
      exact ⟨⟨⟨hs,hu,hd,by omega⟩,hx⟩,by omega⟩
  have hcard : (flags H Prod.fst).card = (i+1) * H.card :=
    card_flags _ _ _ fun v hv => ((hH v).mp hv).1.1
  rw [eq,hcard,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rfl

theorem total_eq (h : Clean p k) :
    (flags (cuts p k) Prod.fst).card = k * (eligiblePairs p k).card := by
  have he : (flags (eligiblePairs p k) id).card = k * (eligiblePairs p k).card :=
    card_flags _ _ _ fun _ hs => (mem_eligiblePairs.mp hs).1
  rw [← he]
  refine card_bij (fun v _ => (v.1.1 ∪ v.1.2,v.2)) ?_ ?_ ?_
  · intro v hv
    obtain ⟨hv,hx⟩ := mem_flags.mp hv
    obtain ⟨hs,hu,hd,hk⟩ := mem_cuts.mp hv
    exact mem_flags.mpr ⟨mem_eligiblePairs.mpr
      ⟨(card_union_of_disjoint hd).trans hk, hs.1.union hu⟩,mem_union.mpr (Or.inl hx)⟩
  · intro v hv w hw he'
    obtain ⟨hv,hx⟩ := mem_flags.mp hv
    obtain ⟨hw,hy⟩ := mem_flags.mp hw
    obtain ⟨hs,_,hd,hk⟩ := mem_cuts.mp hv
    obtain ⟨hs',_,hd',_⟩ := mem_cuts.mp hw
    have hu : v.1.1 ∪ v.1.2 = w.1.1 ∪ w.1.2 := congrArg Prod.fst he'
    have hxy : v.2 = w.2 := congrArg (fun z : EdgeSet n r × (Fin n × Fin r) => z.2) he'
    have hsub : w.1.1 ⊆ v.1.1 ∪ v.1.2 := by rw [hu]; exact subset_union_left
    have hle : (v.1.1 ∪ w.1.1).card ≤ k :=
      (card_le_card (union_subset subset_union_left hsub)).trans_eq
        ((card_union_of_disjoint hd).trans hk)
    have hs_eq := h.circuit_eq hs hs' hle (fun hh =>
      disjoint_left.mp hh hx (by rw [hxy]; exact hy))
    have hu_eq : v.1.2 = w.1.2 := by
      rw [← remove hd,← remove hd',hu,hs_eq]
    exact Prod.ext (Prod.ext hs_eq hu_eq) hxy
  · intro v hv
    obtain ⟨hs,hx⟩ := mem_flags.mp hv
    obtain ⟨hc,hs⟩ := mem_eligiblePairs.mp hs
    have hd := h.double (s := v.1) hs hc.le
    obtain ⟨u,hu,ht,hxu⟩ := circuit_through (s := v.1) hs hd hx
    have hcut : (u,v.1 \ u) ∈ cuts p k := by
      refine mem_cuts.mpr ⟨ht,ClosedRows.sdiff hu ht.1 hd,disjoint_remove _ _,?_⟩
      change u.card + (v.1 \ u).card = k
      rw [card_sdiff_of_subset hu]
      have := card_le_card hu
      omega
    exact ⟨((u,v.1 \ u),v.2),mem_flags.mpr ⟨hcut,hxu⟩,Prod.ext (restore hu) rfl⟩

end Point

theorem pointed_total {n r k : ℕ} {p : Pairing n r} (h : Clean p k) :
    (k:ℝ) * (eligiblePairs p k).card =
      ∑ i ∈ range k, (i+1:ℝ) * apart (circuits p (i+1)) (eligiblePairs p (k-(i+1))) := by
  rw [← Point.count_cuts,Point.total_eq h,Nat.cast_mul]

end Virial.RandomMatching
