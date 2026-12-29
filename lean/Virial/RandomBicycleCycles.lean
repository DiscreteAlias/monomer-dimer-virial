import Virial.RandomBicycleSupport
import Virial.RandomSimpleCyclesParity

/-!
# There are at most three distinct circuits in an odd bicycle

Either circuits avoid each other's vertices, or a meeting pair covers
the support. In the latter case every circuit is determined by two of
the three stubs at a single branch vertex.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle

variable {n d : ℕ} {p : Pairing n d} {s t u v : EdgeSet n d}

def inside (p : Pairing n d) (s : EdgeSet n d) :=
  s.powerset.filter (Circuit p)

theorem mem_inside : u ∈ inside p s ↔ u ⊆ s ∧ Circuit p u := by
  simp [inside]

theorem circuit_size (hu : Circuit p u) : u.card = (vertices p u).card := by
  have hl := hu.doubleRows.1.card_eq
  have hr := hu.doubleRows.2.card_eq
  rw [card_image_of_injective _ p.injective] at hr
  rw [vertices_card]
  omega

theorem circuit_deg (hu : Circuit p u) {x : Vertex n} (hx : x ∈ vertices p u) :
    deg p u x = 2 := by
  have hz := mem_vertices.mp hx
  cases x with
  | inl i => exact (hu.doubleRows.1 i).resolve_left hz
  | inr i => exact (hu.doubleRows.2 i).resolve_left hz

theorem odd_sides (hs : Support p s) (ho : Odd s.card) :
    s.card = 2 * (occupiedRows s).card + 1 ∧
    s.card = 2 * (occupiedRows (s.image p)).card + 1 := by
  have hl : ¬ DoubleRows s := by
    intro h
    have he := h.card_eq
    obtain ⟨k,hk⟩ := ho
    omega
  have hr : ¬ DoubleRows (s.image p) := by
    intro h
    have he := h.card_eq
    rw [card_image_of_injective _ p.injective] at he
    obtain ⟨k,hk⟩ := ho
    omega
  have h1 := hs.closed.1.card_lt hl
  have h2 := hs.closed.2.card_lt hr
  rw [card_image_of_injective _ p.injective] at h2
  have h3 := hs.size
  rw [vertices_card] at h3
  omega

theorem branch_row (hs : Support p s) (ho : Odd s.card) :
    ∃ i, (row s i).card = 3 := by
  have hl := (odd_sides hs ho).1
  have hm : ∑ i ∈ occupiedRows s, ((row s i).card - 2) = 1 := by
    have h : ∑ i ∈ occupiedRows s, ((row s i).card - 2) + ∑ _i ∈ occupiedRows s, 2 =
        s.card := by
      rw [← sum_add_distrib, ← sum_occupiedRows s]
      refine sum_congr rfl fun i hi => Nat.sub_add_cancel ?_
      have he : (row s i).card ≠ 1 := hs.closed.1 i
      have he' : (row s i).card ≠ 0 := mem_occupiedRows.mp hi
      omega
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at h
    omega
  by_contra! hn
  have hz : ∑ i ∈ occupiedRows s, ((row s i).card - 2) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hle : (row s i).card - 2 ≤ 1 := by
      rw [← hm]
      exact single_le_sum (f := fun j => (row s j).card - 2) (fun j hj => Nat.zero_le _) hi
    have := hn i
    omega
  omega

theorem cover (hs : Support p s) (hu : u ∈ inside p s) (hv : v ∈ inside p s)
    (hne : u ≠ v) (hm : (vertices p u ∩ vertices p v).Nonempty) :
    u ∪ v = s := by
  obtain ⟨a,b⟩ := mem_inside.mp hu
  obtain ⟨c,d'⟩ := mem_inside.mp hv
  by_contra he
  have hp := proper hs (union_subset a c) he
  have hclosed := b.1.union d'.1
  have hd : DoubleRows (u ∪ v) ∧ DoubleRows ((u ∪ v).image p) := by
    have hl := Overlap.branch_bound hclosed.1
    have hr := Overlap.branch_bound hclosed.2
    rw [vertices_card] at hp
    rw [card_image_of_injective _ p.injective] at hr
    constructor
    · by_contra h
      have := hclosed.1.card_lt h
      omega
    · by_contra h
      have h' := hclosed.2.card_lt h
      rw [card_image_of_injective _ p.injective] at h'
      omega
  have hdj : Disjoint u v :=
    (b.dichotomy d'.1 hd).resolve_right (fun h => hne (d'.2.2 _ h b.1 b.2.1))
  rw [card_union_of_disjoint hdj,vertices_union,circuit_size b,circuit_size d'] at hp
  have hc := card_union_add_card_inter (vertices p u) (vertices p v)
  have := card_pos.mpr hm
  omega

private theorem meet_row {i : Fin n} (hi : (row s i).card = 3)
    (hu : u ∈ inside p s) (hv : v ∈ inside p s) (he : u ∪ v = s) :
    (row u i).card = 2 := by
  have h1 : (row u i).card = 0 ∨ (row u i).card = 2 := (mem_inside.mp hu).2.doubleRows.1 i
  have h2 : (row v i).card = 0 ∨ (row v i).card = 2 := (mem_inside.mp hv).2.doubleRows.1 i
  have h3 := card_union_le (row u i) (row v i)
  have h4 : row u i ∪ row v i = row s i := by rw [← he,row,row,row,filter_union]
  rw [h4] at h3
  omega

private theorem cover_all (hs : Support p s) (hu : u ∈ inside p s)
    (hv : v ∈ inside p s) (he : u ∪ v = s) (ht : t ∈ inside p s) :
    t ∪ u = s ∨ t ∪ v = s := by
  by_cases hm : (vertices p t ∩ vertices p u).Nonempty
  · by_cases h : t = u
    · exact Or.inr (h.symm ▸ he)
    exact Or.inl (cover hs ht hu h hm)
  have htv : t ⊆ v := by
    intro x hx
    have hxs := (mem_inside.mp ht).1 hx
    rw [← he] at hxs
    refine (mem_union.mp hxs).resolve_left fun hxu => hm ⟨Sum.inl x.1,mem_inter.mpr ⟨?_,?_⟩⟩
    · simp only [vertices]
      have hl : x.1 ∈ occupiedRows t := mem_image.mpr ⟨x,hx,rfl⟩
      simpa [vertices] using hl
    · have hl : x.1 ∈ occupiedRows u := mem_image.mpr ⟨x,hxu,rfl⟩
      simpa [vertices] using hl
  have htv' := (mem_inside.mp hv).2.2.2 _ htv (mem_inside.mp ht).2.1 (mem_inside.mp ht).2.2.1
  exact Or.inl (by rw [htv',union_comm,he])

def branchVertices (p : Pairing n d) (s : EdgeSet n d) :=
  (vertices p s).filter fun x => 2 < deg p s x

theorem branches_le (hs : Support p s) : (branchVertices p s).card ≤ 2 := by
  have h : ∑ x ∈ vertices p s, (deg p s x - 2) = 2 := by
    have he : ∑ x ∈ vertices p s, (deg p s x - 2) + ∑ _x ∈ vertices p s, 2 =
        2*s.card := by
      rw [← sum_add_distrib,← handshake p s]
      exact sum_congr rfl fun x hx => Nat.sub_add_cancel (deg_ge hs.closed hx)
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at he
    have := hs.size
    omega
  rw [← h]
  calc
    _ = ∑ _x ∈ branchVertices p s, 1 := by simp
    _ ≤ ∑ x ∈ branchVertices p s, (deg p s x - 2) := by
      refine sum_le_sum fun x hx => ?_
      have := (mem_filter.mp hx).2
      omega
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _

theorem touches_branch (hs : Support p s) (hu : u ∈ inside p s) :
    ∃ x ∈ branchVertices p s, x ∈ vertices p u := by
  obtain ⟨a,b⟩ := mem_inside.mp hu
  have hne : u ≠ s := by
    rintro rfl
    have := circuit_size b
    have := hs.size
    omega
  obtain ⟨x,hx,hx'⟩ := hs.connected _ a b.2.1 hne
  refine ⟨x,mem_filter.mpr ⟨vertices_mono p a hx,?_⟩,hx⟩
  have h := deg_diff p a x
  rw [circuit_deg b hx] at h
  have := mem_vertices.mp hx'
  omega

theorem three_cycles (hs : Support p s) (ho : Odd s.card) : (inside p s).card ≤ 3 := by
  by_cases he : ∃ u ∈ inside p s, ∃ v ∈ inside p s, u ∪ v = s
  · obtain ⟨u,hu,v,hv,he⟩ := he
    obtain ⟨i,hi⟩ := branch_row hs ho
    have hd (a) (ha : a ∈ inside p s) : (row a i).card = 2 := by
      rcases cover_all hs hu hv he ha with h|h
      · exact meet_row hi ha hu h
      · exact meet_row hi ha hv h
    have hvx (a) (ha : a ∈ inside p s) : Sum.inl i ∈ vertices p a := by
      apply mem_vertices.mpr
      change (row a i).card ≠ 0
      rw [hd a ha]
      decide
    calc
      _ ≤ ((row s i).powersetCard 2).card := by
        apply card_le_card_of_injOn (fun a => row a i)
        · intro a ha
          refine mem_powersetCard.mpr ⟨?_,hd a ha⟩
          intro x hx
          exact mem_filter.mpr ⟨(mem_inside.mp ha).1 (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
        · intro a ha b hb hab
          change row a i = row b i at hab
          by_contra hne
          have hc := cover hs ha hb hne ⟨_,mem_inter.mpr ⟨hvx a ha,hvx b hb⟩⟩
          have heq : row s i = row b i := by
            rw [← hc,row,filter_union,show a.filter (fun x => x.1 = i) = row b i from hab]
            simp [row]
          have := hd b hb
          rw [heq,this] at hi
          contradiction
      _ = 3 := by rw [card_powersetCard,hi]; decide
  · have hex (a : EdgeSet n d) (ha : a ∈ inside p s) := touches_branch hs ha
    have hpos : 0 < (vertices p s).card := by
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by have := hs.size; omega)
      have hmem : x.1 ∈ occupiedRows s := mem_image.mpr ⟨x,hx,rfl⟩
      have hl := card_pos.mpr (show (occupiedRows s).Nonempty from ⟨x.1,hmem⟩)
      rw [vertices_card]
      omega
    obtain ⟨v,hv⟩ := card_pos.mp hpos
    letI : Nonempty (Vertex n) := ⟨v⟩
    choose! f hf hg using hex
    suffices (inside p s).card ≤ (branchVertices p s).card from
      this.trans ((branches_le hs).trans (by decide))
    refine card_le_card_of_injOn f (fun a ha => hf a ha) ?_
    intro a ha b hb hab
    by_contra hne
    have hm : (vertices p a ∩ vertices p b).Nonempty :=
      ⟨f a,mem_inter.mpr ⟨hg a ha,hab.symm ▸ hg b hb⟩⟩
    exact he ⟨a,ha,b,hb,cover hs ha hb hne hm⟩

end Virial.RandomMatching.Bicycle
