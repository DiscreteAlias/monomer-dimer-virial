import Virial.RandomNoiseKernel
import Virial.RandomCircuitMean

/-! Rooted alternating words with two distinct ports at each vertex.
Both directions of a parallel pair are included. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open Stein Forcing
open scoped Fin.NatCast
variable {n r k : ℕ}

abbrev Slots (r : ℕ) := {x : Fin r × Fin r // x.1 ≠ x.2}
abbrev Turn (n r : ℕ) := Fin n × Slots r
abbrev Side (n r k : ℕ) := Fin k → Turn n r

def enter (x : Turn n r) : Stub n r := (x.1,x.2.val.1)
def leave (x : Turn n r) : Stub n r := (x.1,x.2.val.2)

theorem enter_ne (x : Turn n r) : enter x ≠ leave x :=
  fun he => x.2.property (congrArg Prod.snd he)

def fresh (s : Side n r k) := Function.Injective (fun i => (s i).1)
def ends (s : Side n r k) : Fin k ⊕ Fin k → Stub n r :=
  Sum.elim (enter ∘ s) (leave ∘ s)

def slots (s : Side n r k) := univ.image (ends s)

variable {s t : Side n r k}

theorem ends_inj (hs : fresh s) : Function.Injective (ends s) := by
  rintro (i|i) (j|j) he
  · exact congrArg Sum.inl (hs (congrArg (fun x : Stub n r => x.1) he))
  · obtain rfl : i = j := hs (congrArg (fun x : Stub n r => x.1) he)
    exact (enter_ne _ he).elim
  · obtain rfl : i = j := hs (congrArg (fun x : Stub n r => x.1) he)
    exact (enter_ne _ he.symm).elim
  · exact congrArg Sum.inr (hs (congrArg (fun x : Stub n r => x.1) he))

theorem slots_card (hs : fresh s) : (slots s).card = 2*k := by
  rw [slots,card_image_of_injective _ (ends_inj hs),card_univ,Fintype.card_sum,
    Fintype.card_fin,two_mul]

theorem mem_slots {x : Stub n r} : x ∈ slots s ↔ ∃ i, x = enter (s i) ∨ x = leave (s i) := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    cases i with
    | inl j => exact ⟨j,Or.inl rfl⟩
    | inr j => exact ⟨j,Or.inr rfl⟩
  · rintro ⟨i,rfl|rfl⟩
    · exact mem_image.mpr ⟨Sum.inl i,mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨Sum.inr i,mem_univ _,rfl⟩

theorem row_unique (hs : fresh s) {x : Stub n r} (hx : x ∈ slots s)
    {i : Fin k} (he : x.1 = (s i).1) : x = enter (s i) ∨ x = leave (s i) := by
  obtain ⟨j,rfl|rfl⟩ := mem_slots.mp hx
  · exact Or.inl (by rw [show j = i from hs he])
  · exact Or.inr (by rw [show j = i from hs he])

theorem both_or_neither (hs : fresh s) {U : EdgeSet n r} (hu : U ⊆ slots s)
    (he : Eligible U) (i : Fin k) : enter (s i) ∈ U ↔ leave (s i) ∈ U := by
  have h := he (s i).1
  constructor
  · intro ha
    by_contra hb
    apply h
    rw [card_eq_one]
    refine ⟨enter (s i),?_⟩
    ext x
    rw [mem_filter,mem_singleton]
    exact ⟨fun e => (row_unique hs (hu e.1) e.2).resolve_right
      (fun hh => hb (hh ▸ e.1)),by rintro rfl; exact ⟨ha,rfl⟩⟩
  · intro hb
    by_contra ha
    apply h
    rw [card_eq_one]
    refine ⟨leave (s i),?_⟩
    ext x
    rw [mem_filter,mem_singleton]
    exact ⟨fun e => (row_unique hs (hu e.1) e.2).resolve_left
      (fun hh => ha (hh ▸ e.1)),by rintro rfl; exact ⟨hb,rfl⟩⟩

theorem eligible_slots (s : Side n r k) : Eligible (slots s) := by
  intro j h
  obtain ⟨x,he⟩ := card_eq_one.mp h
  have hx := mem_filter.mp (show x ∈ (slots s).filter (fun y => y.1 = j) by simp [he])
  obtain ⟨i,hi⟩ := mem_slots.mp hx.1
  have hh : (s i).1 = j := by rcases hi with rfl|rfl <;> exact hx.2
  have ha : enter (s i) ∈ (slots s).filter (fun y => y.1 = j) :=
    mem_filter.mpr ⟨mem_slots.mpr ⟨i,Or.inl rfl⟩,hh⟩
  have hb : leave (s i) ∈ (slots s).filter (fun y => y.1 = j) :=
    mem_filter.mpr ⟨mem_slots.mpr ⟨i,Or.inr rfl⟩,hh⟩
  rw [he,mem_singleton] at ha hb
  exact enter_ne _ (ha.trans hb.symm)

variable [NeZero k]

def runs (p : Pairing n r) (s t : Side n r k) :=
  ∀ i, p (enter (s i)) = enter (t i) ∧ p (leave (s (i+1))) = leave (t i)

variable {p : Pairing n r}

theorem runs_image (h : runs p s t) : (slots s).image p = slots t := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨i,rfl|rfl⟩ := mem_slots.mp hy
    · exact mem_slots.mpr ⟨i,Or.inl (h i).1⟩
    · exact mem_slots.mpr ⟨i-1,Or.inr (by simpa using (h (i-1)).2)⟩
  · intro hx
    obtain ⟨i,rfl|rfl⟩ := mem_slots.mp hx
    · exact mem_image.mpr ⟨_,mem_slots.mpr ⟨i,Or.inl rfl⟩,(h i).1⟩
    · exact mem_image.mpr ⟨_,mem_slots.mpr ⟨i+1,Or.inr rfl⟩,(h i).2⟩

theorem runs_circuit (hs : fresh s) (ht : fresh t) (h : runs p s t) :
    Circuit p (slots s) := by
  refine ⟨⟨eligible_slots _,by rw [runs_image h]; exact eligible_slots _⟩,
    ⟨_,mem_slots.mpr ⟨0,Or.inl rfl⟩⟩,?_⟩
  intro U hu he hn
  have hb := both_or_neither hs hu he.1
  have hr := both_or_neither ht (show U.image p ⊆ slots t by
    rw [← runs_image h]; exact Finset.image_mono p hu) he.2
  have next (i) (hi : enter (s i) ∈ U) : enter (s (i+1)) ∈ U := by
    have hw := (hr i).mp (mem_image.mpr ⟨_,hi,(h i).1⟩)
    rw [← (h i).2] at hw
    obtain ⟨x,hx,he⟩ := mem_image.mp hw
    exact (hb _).mpr (p.injective he ▸ hx)
  obtain ⟨x,hx⟩ := hn
  obtain ⟨j,hj⟩ := mem_slots.mp (hu hx)
  have h₀ : enter (s j) ∈ U := by
    rcases hj with rfl|rfl
    · exact hx
    · exact (hb _).mpr hx
  have all (m : ℕ) : enter (s (j+m)) ∈ U := by
    induction m with
    | zero => simpa using h₀
    | succ m ih => rw [Nat.cast_succ,← add_assoc]; exact next _ ih
  apply Subset.antisymm hu
  intro y hy
  obtain ⟨i,hi⟩ := mem_slots.mp hy
  have hh : enter (s i) ∈ U := by simpa using all (i-j).val
  rcases hi with rfl|rfl
  · exact hh
  · exact (hb _).mp hh

end Virial.RandomMatching.Inverse.Noise
