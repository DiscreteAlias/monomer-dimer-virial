import Virial.RandomBicycleChains
import Virial.RandomBicycleRepeat

/-!
# Free segments and the length charge of an actual circuit

For each critical pair, construct a partition of the first extension
that works simultaneously for all its circuits. The statement for the
second one follows by symmetry.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle

variable {n d : ℕ} {p : Pairing n d} {s u a b c : EdgeSet n d} {W : Finset (Vertex n)}

theorem critical_swap (h : critical p (s,u)) : critical p (u,s) := by
  obtain ⟨hne,hm,he⟩ := h
  exact ⟨Ne.symm hne,by simpa only [inter_comm] using hm,
    by simpa only [union_comm] using he⟩

theorem interior_size (hs : Support p s) (W : Finset (Vertex n)) :
    (vertices p s \ W).card ≤ (interior p s W).card + branching p s W := by
  have he : (interior p s W).card =
      ∑ v ∈ vertices p s \ W, if deg p s v = 2 then 1 else 0 := by
    rw [← sum_filter]
    simp [interior]
  rw [he,branching,← sum_add_distrib]
  calc
    _ = ∑ _v ∈ vertices p s \ W, 1 := by simp
    _ ≤ _ := by
      refine sum_le_sum fun v hv => ?_
      have := deg_ge hs.closed (mem_sdiff.mp hv).1
      split <;> omega

theorem fresh_size (hs : Support p s) (hu : Support p u) (hc : critical p (s,u)) :
    let W := vertices p s ∩ vertices p u
    let a := s \ (s ∩ u)
    a.Nonempty ∧ a.card ≤ (innerSet p s W a).card + 1 + branching p s W := by
  let W := vertices p s ∩ vertices p u
  let a := s \ (s ∩ u)
  have h := (critical_attachments hs hu hc).1
  have hm : s = a ∪ (s ∩ u) := (sdiff_union_of_subset inter_subset_left).symm
  have hi : innerSet p s W a = interior p s W := by
    refine Subset.antisymm inter_subset_left ?_
    intro x hx
    obtain ⟨hv,hn⟩ := mem_sdiff.mp (mem_filter.mp hx).1
    rw [hm,vertices_union,h] at hv
    exact mem_inter.mpr ⟨hx,(mem_union.mp hv).resolve_right hn⟩
  have hsize : a.card = (vertices p s \ W).card + 1 := by
    have he := hc.2.2
    change (s ∪ u).card = (vertices p (s ∪ u)).card + 2 at he
    have h1 := union_size hs hu
    have h2 := hs.size
    have h3 : a.card + (s ∩ u).card = s.card := card_sdiff_add_card_eq_card inter_subset_left
    have h4 := card_sdiff_add_card_eq_card (show W ⊆ vertices p s from inter_subset_left)
    change (s ∪ u).card + (s ∩ u).card = (vertices p (s ∪ u)).card + W.card + 2 at h1
    omega
  change a.Nonempty ∧ a.card ≤ (innerSet p s W a).card + 1 + branching p s W
  rw [← card_pos,hi]
  have := interior_size hs W
  omega

structure Segments (p : Pairing n d) (s u a b : EdgeSet n d) : Prop where
  partition : s \ (s ∩ u) = a ∪ b
  disjoint : Disjoint a b
  first : Chain p s (vertices p s ∩ vertices p u) a
  second : b = ∅ ∨ Chain p s (vertices p s ∩ vertices p u) b

theorem critical_segments (hs : Support p s) (hu : Support p u) (hc : critical p (s,u)) :
    ∃ a b, Segments p s u a b ∧ (branching p s (vertices p s ∩ vertices p u) = 0 → b = ∅) := by
  obtain ⟨hw,hcase⟩ := critical_attachments hs hu hc
  obtain ⟨hn,he⟩ := fresh_size hs hu hc
  have ha := whole_fresh (s := s) hw.le
  rcases hcase with h | h
  · rw [h.2,add_zero] at he
    exact ⟨_,∅,⟨by rw [union_empty],by simp,tight_chain hs sdiff_subset ha hn he,Or.inl rfl⟩,
      fun _ => rfl⟩
  · rw [h.2,add_assoc] at he
    obtain ⟨a,b,hp,hd,ha',hb⟩ := split_chains hs sdiff_subset ha hn he
    exact ⟨a,b,⟨hp,hd,ha',hb⟩,fun h0 => by have := h.2; omega⟩

theorem Chain.all_or_none (ha : Chain p s W a) (hc : c ∈ inside p s) :
    a ∩ c = a ∨ a ∩ c = ∅ := by
  by_cases hn : (a ∩ c).Nonempty
  · exact Or.inl (ha.minimal _ inter_subset_left (ha.whole.inter (whole_cycle hc W)) hn)
  · exact Or.inr (not_nonempty_iff_eq_empty.mp hn)

def bit (a c : EdgeSet n d) := if (a ∩ c).Nonempty then 1 else 0

theorem Chain.length (ha : Chain p s W a) (hc : c ∈ inside p s) :
    (a ∩ c).card = bit a c * a.card := by
  rcases ha.all_or_none hc with h|h
  · simp [bit,h,ha.nonempty]
  · simp [bit,h]

theorem length_charge (hz : Segments p s u a b) (hc : c ∈ inside p s) :
    c.card = (c ∩ u).card + bit a c * a.card + bit b c * b.card := by
  have hsc := (mem_inside.mp hc).1
  have h1 : c \ (c ∩ u) = (a ∩ c) ∪ (b ∩ c) := by
    have hx : c \ (c ∩ u) = (s \ (s ∩ u)) ∩ c := by
      ext i
      have : i ∈ c → i ∈ s := fun h => hsc h
      simp only [mem_sdiff,mem_inter]
      tauto
    rw [hx,hz.partition]
    ext i
    simp only [mem_union,mem_inter]
    tauto
  have hd : Disjoint (a ∩ c) (b ∩ c) := hz.disjoint.mono inter_subset_left inter_subset_left
  have hb : (b ∩ c).card = bit b c * b.card := by
    rcases hz.second with h|h
    · simp [h]
    · exact h.length hc
  have h := card_sdiff_add_card_eq_card (show c ∩ u ⊆ c from inter_subset_left)
  rw [h1,card_union_of_disjoint hd,hz.first.length hc,hb] at h
  omega

/-- The charge entering the geometric repetition estimate is positive,
including the case of a circuit lying wholly in the common edges. -/
def cycleRoute (hz : Segments p s u a b) (hc : c ∈ inside p s) : Route where
  fixed := (c ∩ u).card
  first := bit a c
  second := bit b c
  pays := by
    have h := card_pos.mpr (mem_inside.mp hc).2.2.1
    rw [length_charge hz hc] at h
    by_contra hn
    rw [show bit a c = 0 by omega,show bit b c = 0 by omega,zero_mul,zero_mul] at h
    omega

end Virial.RandomMatching.Bicycle
