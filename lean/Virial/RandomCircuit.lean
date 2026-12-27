import Virial.RandomOccupUnion

/-!
A circuit is a minimal nonempty edge set with no singleton row at
either end. In a double-row union it is exactly one cycle, including
a possible parallel pair. This definition uses the left stub as edge ID.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching

abbrev EdgeSet (n r : ℕ) := Finset (Fin n × Fin r)
variable {n r : ℕ} {p : Pairing n r} {s t u : EdgeSet n r}

def ClosedRows (p : Pairing n r) (s : EdgeSet n r) : Prop :=
  Eligible s ∧ Eligible (s.image p)

def Circuit (p : Pairing n r) (s : EdgeSet n r) : Prop :=
  ClosedRows p s ∧ s.Nonempty ∧
    ∀ t ⊆ s, ClosedRows p t → t.Nonempty → t = s

def circuits (p : Pairing n r) (d : ℕ) : Finset (EdgeSet n r) :=
  univ.filter fun s => s.card = d ∧ Circuit p s

def circuitCount (p : Pairing n r) (d : ℕ) : ℝ := (circuits p d).card

theorem mem_circuits {d : ℕ} :
    s ∈ circuits p d ↔ s.card = d ∧ Circuit p s := by simp [circuits]

theorem circuits_sub (p : Pairing n r) (d : ℕ) : circuits p d ⊆ eligiblePairs p d := by
  intro s h
  obtain ⟨hc,h⟩ := mem_circuits.mp h
  exact mem_eligiblePairs.mpr ⟨hc,h.1⟩

theorem circuitCount_nonneg (p : Pairing n r) (d : ℕ) : 0 ≤ circuitCount p d :=
  Nat.cast_nonneg _

theorem circuitCount_le (p : Pairing n r) (d : ℕ) :
    circuitCount p d ≤ (eligiblePairs p d).card :=
  Nat.cast_le.mpr (card_le_card (circuits_sub p d))

theorem ClosedRows.union (a : ClosedRows p s) (b : ClosedRows p t) :
    ClosedRows p (s ∪ t) :=
  ⟨Occupancy.eligible_union a.1 b.1,
   by rw [image_union]; exact Occupancy.eligible_union a.2 b.2⟩

private theorem eligible_sdiff {s t : EdgeSet n r} (h : s ⊆ t)
    (a : Eligible s) (b : DoubleRows t) : Eligible (t \ s) := by
  intro i
  have hs : (s.filter fun a => a.1 = i) ⊆ t.filter (fun a => a.1 = i) :=
    fun _ hx => mem_filter.mpr ⟨h (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
  have he : (t \ s).filter (fun a => a.1 = i) =
      t.filter (fun a => a.1 = i) \ s.filter (fun a => a.1 = i) := by
    ext x
    simp only [mem_filter,mem_sdiff]
    tauto
  rw [he, card_sdiff_of_subset hs]
  have := a i
  rcases b i with h|h <;> omega

theorem ClosedRows.sdiff (h : s ⊆ t) (a : ClosedRows p s)
    (b : DoubleRows t ∧ DoubleRows (t.image p)) : ClosedRows p (t \ s) := by
  refine ⟨eligible_sdiff h a.1 b.1, ?_⟩
  have he : (t \ s).image p = t.image p \ s.image p := by
    ext y
    obtain ⟨x,rfl⟩ := p.surjective y
    simp only [mem_sdiff, mem_image, p.injective.eq_iff, exists_eq_right]
  rw [he]
  exact eligible_sdiff (image_mono p h) a.2 b.2

theorem Circuit.dichotomy (a : Circuit p s) (b : ClosedRows p t)
    (h : DoubleRows (s ∪ t) ∧ DoubleRows ((s ∪ t).image p)) :
    Disjoint s t ∨ s ⊆ t := by
  have he := ClosedRows.sdiff (show t ⊆ s ∪ t from subset_union_right) b h
  rw [union_sdiff_right] at he
  by_cases hx : (s \ t).Nonempty
  · have eq := a.2.2 (s \ t) sdiff_subset he hx
    exact Or.inl (sdiff_eq_self_iff_disjoint.mp eq)
  · exact Or.inr (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hx))

theorem circuit_through {x : Fin n × Fin r} (hs : ClosedRows p s)
    (hd : DoubleRows s ∧ DoubleRows (s.image p)) (hx : x ∈ s) :
    ∃ t ⊆ s, Circuit p t ∧ x ∈ t := by
  let F := s.powerset.filter fun t => ClosedRows p t ∧ x ∈ t
  have hsF : s ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hs,hx⟩
  obtain ⟨t,ht,hm⟩ := exists_min_image F card ⟨_,hsF⟩
  obtain ⟨hts,ht',hxt⟩ := mem_filter.mp ht
  have h := mem_powerset.mp hts
  refine ⟨t,h,⟨ht',⟨_,hxt⟩,?_⟩,hxt⟩
  intro u hu hu' hne
  by_cases hxu : x ∈ u
  · exact eq_of_subset_of_card_le hu (hm u
      (mem_filter.mpr ⟨mem_powerset.mpr (hu.trans h),hu',hxu⟩))
  · have htD := And.intro (Occupancy.double_of_subset h ht'.1 hd.1)
      (Occupancy.double_of_subset (image_mono p h) ht'.2 hd.2)
    have hle := hm (t \ u) (mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans h),
      ClosedRows.sdiff hu hu' htD, mem_sdiff.mpr ⟨hxt,hxu⟩⟩)
    rw [card_sdiff_of_subset hu] at hle
    have := card_pos.mpr hne
    have := card_le_card hu
    omega

def apart (F G : Finset (EdgeSet n r)) : ℝ :=
  (((F ×ˢ G).filter (fun u => Disjoint u.1 u.2)).card : ℝ)

end Virial.RandomMatching
