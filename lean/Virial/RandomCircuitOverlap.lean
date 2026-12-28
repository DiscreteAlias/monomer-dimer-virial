import Virial.RandomPoint
import Virial.RandomOccupRows

/-!
# Multiplicity of overlapping circuit pairs

Two distinct circuits sharing an edge have a union of positive excess.
Inside a fixed such union it suffices to record membership of the edges
incident to vertices of degree at least three. There are at most six
times the excess many such edges. This bound remains useful at growing
orders, since the exponential cost depends only on the excess.
-/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Overlap

variable {n r i k : ℕ} {p : Pairing n r} {s t u v : EdgeSet n r}

def pairs (p : Pairing n r) (i k : ℕ) : Finset (EdgeSet n r × EdgeSet n r) :=
  (Point.meeting (circuits p i) (circuits p k)).filter (fun z => z.1 ≠ z.2)

def fiber (p : Pairing n r) (i k : ℕ) (u : EdgeSet n r) :=
  (pairs p i k).filter (fun z => z.1 ∪ z.2 = u)

def excess (p : Pairing n r) (u : EdgeSet n r) : ℕ :=
  u.card - ((occupiedRows u).card + (occupiedRows (u.image p)).card)

theorem mem_pairs {z : EdgeSet n r × EdgeSet n r} :
    z ∈ pairs p i k ↔ (z.1.card = i ∧ Circuit p z.1) ∧
      (z.2.card = k ∧ Circuit p z.2) ∧ ¬ Disjoint z.1 z.2 ∧ z.1 ≠ z.2 := by
  rw [pairs,mem_filter,Point.mem_meeting,mem_circuits,mem_circuits]
  tauto

theorem product (p : Pairing n r) (i k : ℕ) :
    circuitCount p i * circuitCount p k =
      apart (circuits p i) (circuits p k) + (if i = k then circuitCount p i else 0) +
        (pairs p i k).card := by
  let F := Point.meeting (circuits p i) (circuits p k)
  let D := F.filter (fun z => z.1 = z.2)
  have hcard : (D.card:ℝ) = if i = k then circuitCount p i else 0 := by
    by_cases hik : i = k
    · subst k
      rw [if_pos rfl,circuitCount]
      apply congrArg Nat.cast
      refine card_bij (fun z _ => z.1) ?_ ?_ ?_
      · exact fun _ hz => (Point.mem_meeting.mp (mem_filter.mp hz).1).1
      · intro a ha b hb h
        exact Prod.ext h ((mem_filter.mp ha).2.symm.trans (h.trans (mem_filter.mp hb).2))
      · intro a ha
        obtain ⟨x,hx⟩ := (mem_circuits.mp ha).2.2.1
        exact ⟨(a,a),mem_filter.mpr ⟨Point.mem_meeting.mpr
          ⟨ha,ha,fun h => disjoint_left.mp h hx hx⟩,rfl⟩,rfl⟩
    · rw [if_neg hik]
      have he : D = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
        obtain ⟨hm,he⟩ := mem_filter.mp hz
        obtain ⟨ha,hb,_⟩ := Point.mem_meeting.mp hm
        exact hik (((mem_circuits.mp ha).1.symm.trans (congrArg card he)).trans
          (mem_circuits.mp hb).1)
      rw [he,card_empty,Nat.cast_zero]
  have hsplit : D.card + (pairs p i k).card = F.card :=
    card_filter_add_card_filter_not (s := F) (fun z => z.1 = z.2)
  rw [← hcard,add_assoc,← Nat.cast_add,hsplit]
  exact Point.product _ _

def thick (u : EdgeSet n r) : Finset (Fin n) :=
  (occupiedRows u).filter (fun j => 2 < (u.filter (fun a => a.1 = j)).card)

def branch (u : EdgeSet n r) : EdgeSet n r :=
  u.filter (fun x => x.1 ∈ thick u)

def marks (p : Pairing n r) (u : EdgeSet n r) : EdgeSet n r :=
  branch u ∪ (branch (u.image p)).image p.symm

theorem branch_bound (hu : Eligible u) :
    (branch u).card + 6 * (occupiedRows u).card ≤ 3 * u.card := by
  let d (j : Fin n) := (u.filter (fun a => a.1 = j)).card
  have hb : (branch u).card = ∑ j ∈ occupiedRows u, if 2 < d j then d j else 0 := by
    rw [branch,← sum_card_fiberwise_eq_card_filter]
    unfold thick
    rw [sum_filter]
  calc
    _ = ∑ j ∈ occupiedRows u, ((if 2 < d j then d j else 0) + 6) := by
      rw [sum_add_distrib,hb]
      simp [Nat.mul_comm]
    _ ≤ ∑ j ∈ occupiedRows u, 3 * d j := by
      refine sum_le_sum fun j hj => ?_
      have h₀ : d j ≠ 0 := mem_occupiedRows.mp hj
      have h₁ : d j ≠ 1 := hu j
      split <;> omega
    _ = 3 * u.card := by rw [← mul_sum,show ∑ j ∈ occupiedRows u, d j = u.card
        from sum_occupiedRows u]

theorem marks_bound (hu : ClosedRows p u) : (marks p u).card ≤ 6 * excess p u := by
  have hl := branch_bound hu.1
  have hr := branch_bound hu.2
  rw [card_image_of_injective _ p.injective] at hr
  unfold marks excess
  refine (card_union_le _ _).trans ?_
  rw [card_image_of_injective _ p.symm.injective]
  omega

/-- The only way removing an eligible set can create a singleton row
is by separating memberships at a branching vertex. -/
private theorem eligible_diff (hs : Eligible s) (ht : Eligible t)
    (hsu : s ⊆ u) (htu : t ⊆ u) (h : ∀ x ∈ s, x ∈ branch u → x ∈ t) :
    Eligible (s \ t) := by
  intro i hi
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((s \ t).filter (fun e => e.1 = i)).card by omega)
  obtain ⟨hx,hxi⟩ := mem_filter.mp hx
  obtain ⟨hxs,hxt⟩ := mem_sdiff.mp hx
  let S := s.filter (fun e => e.1 = i)
  let T := t.filter (fun e => e.1 = i)
  let U := u.filter (fun e => e.1 = i)
  have hsu' : S ⊆ U := fun _ hy => mem_filter.mpr
    ⟨hsu (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
  have htu' : T ⊆ U := fun _ hy => mem_filter.mpr
    ⟨htu (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
  have h₀ : 0 < S.card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hxs,hxi⟩⟩
  have h₁ : S.card ≠ 1 := hs i
  have h₂ : T.card ≠ 1 := ht i
  have hbig : 2 < U.card := by
    by_contra! hle
    have hts : T ⊆ S := htu'.trans (eq_of_subset_of_card_le hsu' (by omega)).ge
    have he : (s \ t).filter (fun e => e.1 = i) = S \ T := by
      ext y
      simp only [S,T,mem_filter,mem_sdiff]
      tauto
    rw [he,card_sdiff_of_subset hts] at hi
    have := card_le_card hsu'
    omega
  apply hxt
  refine h x hxs (mem_filter.mpr ⟨hsu hxs,?_⟩)
  rw [hxi]
  exact mem_filter.mpr ⟨mem_occupiedRows.mpr (show U.card ≠ 0 by omega),hbig⟩

private theorem compare_traces (hs : Circuit p s) (ht : Circuit p t)
    (hsu : s ⊆ u) (htu : t ⊆ u) (h : s ∩ marks p u ⊆ t ∩ marks p u) :
    Disjoint s t ∨ s = t := by
  have hd : ClosedRows p (s \ t) := by
    refine ⟨eligible_diff hs.1.1 ht.1.1 hsu htu (fun x hx hb =>
      (mem_inter.mp (h (mem_inter.mpr ⟨hx,mem_union.mpr (Or.inl hb)⟩))).1),?_⟩
    have he : (s \ t).image p = s.image p \ t.image p := by
      ext y
      obtain ⟨x,rfl⟩ := p.surjective y
      simp only [mem_sdiff,mem_image,p.injective.eq_iff,exists_eq_right]
    rw [he]
    refine eligible_diff hs.1.2 ht.1.2 (image_mono p hsu) (image_mono p htu) ?_
    intro y hy hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have hm : x ∈ marks p u := mem_union.mpr (Or.inr
      (mem_image.mpr ⟨p x,hb,p.symm_apply_apply x⟩))
    exact mem_image_of_mem _ (mem_inter.mp (h (mem_inter.mpr ⟨hx,hm⟩))).1
  by_cases hx : (s \ t).Nonempty
  · exact Or.inl (sdiff_eq_self_iff_disjoint.mp (hs.2.2 _ sdiff_subset hd hx))
  · have hst := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hx)
    exact Or.inr (ht.2.2 s hst hs.1 hs.2.1)

theorem trace_injective (hs : Circuit p s) (ht : Circuit p t) (hv : Circuit p v)
    (hst : ¬ Disjoint s t) (hne : s ≠ t) (hsu : s ⊆ u) (htu : t ⊆ u) (hvu : v ⊆ u)
    (he : s ∩ marks p u = v ∩ marks p u) : s = v := by
  refine (compare_traces hs hv hsu hvu he.le).resolve_left ?_
  intro hd
  have hsub : s ∩ marks p u ⊆ t ∩ marks p u := by
    intro x hx
    have hx' : x ∈ v ∩ marks p u := he ▸ hx
    exact (disjoint_left.mp hd (mem_inter.mp hx).1 (mem_inter.mp hx').1).elim
  exact hne ((compare_traces hs ht hsu htu hsub).resolve_left hst)

theorem fiber_exceptional (hf : (fiber p i k u).Nonempty) :
    u ∈ exceptionalPairs p u.card ∧ 0 < excess p u ∧ u.card ≤ i+k := by
  obtain ⟨z,hz⟩ := hf
  obtain ⟨hp,he⟩ := mem_filter.mp hz
  obtain ⟨⟨hi,hs⟩,⟨hk,ht⟩,hd,hne⟩ := mem_pairs.mp hp
  have hu : ClosedRows p u := he ▸ hs.1.union ht.1
  have hn : ¬ (DoubleRows u ∧ DoubleRows (u.image p)) := by
    intro h
    rw [← he] at h
    exact hne (ht.2.2 _ ((hs.dichotomy ht.1 h).resolve_left hd) hs.1 hs.2.1)
  refine ⟨mem_sdiff.mpr ⟨mem_eligiblePairs.mpr ⟨rfl,hu⟩,
      fun h => hn (mem_doublePairs.mp h).2⟩,?_,?_⟩
  · have h₁ := branch_bound hu.1
    have h₂ := branch_bound hu.2
    rw [card_image_of_injective _ p.injective] at h₂
    have hc := card_image_of_injective u p.injective
    unfold excess
    by_cases ha : DoubleRows u
    · have := hu.2.card_lt (fun hb => hn ⟨ha,hb⟩)
      omega
    · have := hu.1.card_lt ha
      omega
  · rw [← he]
    exact (card_union_le _ _).trans_eq (by rw [hi,hk])

theorem fiber_card (p : Pairing n r) (i k : ℕ) (u : EdgeSet n r) :
    (fiber p i k u).card ≤ 2^(12 * excess p u) := by
  by_cases hf : (fiber p i k u).Nonempty
  · have hu := (mem_eligiblePairs.mp (mem_sdiff.mp (fiber_exceptional hf).1).1).2
    let B := marks p u
    let f (z : EdgeSet n r × EdgeSet n r) := (z.1 ∩ B, z.2 ∩ B)
    have hinj : ((fiber p i k u).image f).card = (fiber p i k u).card := by
      apply card_image_of_injOn
      intro a ha b hb he
      obtain ⟨ha,ha'⟩ := mem_filter.mp ha
      obtain ⟨hb,hb'⟩ := mem_filter.mp hb
      obtain ⟨⟨_,hs⟩,⟨_,ht⟩,hd,hne⟩ := mem_pairs.mp ha
      obtain ⟨⟨_,hv⟩,⟨_,hw⟩,_⟩ := mem_pairs.mp hb
      have hsu : a.1 ⊆ u := ha' ▸ subset_union_left
      have htu : a.2 ⊆ u := ha' ▸ subset_union_right
      have hvu : b.1 ⊆ u := hb' ▸ subset_union_left
      have hwu : b.2 ⊆ u := hb' ▸ subset_union_right
      exact Prod.ext (trace_injective hs ht hv hd hne hsu htu hvu (congrArg Prod.fst he))
        (trace_injective ht hs hw (fun h => hd h.symm) (Ne.symm hne) htu hsu hwu
          (congrArg Prod.snd he))
    have hsub : (fiber p i k u).image f ⊆ B.powerset ×ˢ B.powerset := by
      intro z hz
      obtain ⟨a,_,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
        mem_powerset.mpr inter_subset_right⟩
    have h := card_le_card hsub
    rw [hinj,card_product,card_powerset,← pow_add] at h
    refine h.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ?_)
    have hb : B.card ≤ 6 * excess p u := marks_bound hu
    omega
  · rw [not_nonempty_iff_eq_empty.mp hf,card_empty]
    exact Nat.zero_le _


/-- Regroup all ordered pairs first by the size of their union,
then by that union. -/
theorem pairs_bound (p : Pairing n r) (i k : ℕ) :
    ((pairs p i k).card:ℝ) ≤ ∑ e ∈ range (i+k+1),
      ∑ u ∈ exceptionalPairs p e, (2:ℝ)^(12 * excess p u) := by
  let join (z : EdgeSet n r × EdgeSet n r) := z.1 ∪ z.2
  have hu (z) (hz : z ∈ pairs p i k) :
      join z ∈ exceptionalPairs p (join z).card ∧
      0 < excess p (join z) ∧ (join z).card ≤ i+k :=
    fiber_exceptional (i := i) (k := k) ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩
  have he : (pairs p i k).filter (fun z => (join z).card ∈ range (i+k+1)) =
      pairs p i k := filter_eq_self.mpr (fun z hz => mem_range_succ_iff.mpr (hu z hz).2.2)
  rw [← he, ← sum_card_fiberwise_eq_card_filter, Nat.cast_sum]
  refine sum_le_sum fun e _ => ?_
  have he' : (pairs p i k).filter (fun z => (join z).card = e) =
      (pairs p i k).filter (fun z => join z ∈ exceptionalPairs p e) := by
    ext z
    rw [mem_filter,mem_filter]
    constructor
    · rintro ⟨hz,h⟩
      exact ⟨hz,h ▸ (hu z hz).1⟩
    · exact fun h => ⟨h.1,(mem_eligiblePairs.mp (mem_sdiff.mp h.2).1).1⟩
  rw [he', ← sum_card_fiberwise_eq_card_filter, Nat.cast_sum]
  refine sum_le_sum fun u _ => ?_
  change ((fiber p i k u).card:ℝ) ≤ _
  exact_mod_cast fiber_card p i k u

end Virial.RandomMatching.Overlap
