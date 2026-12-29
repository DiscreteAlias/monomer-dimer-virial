import Virial.RandomNoiseOverlap

/-! Optimization over all decision regions on the supplied real-valued count.
The finite observation space ensures attainment of this infimum. -/
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation

variable {n r k m : ℕ}

/-- Decide for the first hypothesis on A. The sum is twice the equal-prior error. -/
def countError (P Q : Law (Pairing n r)) (k : ℕ) (A : Set ℝ) :=
  eventMass P {p | observation p k ∉ A} + eventMass Q {p | observation p k ∈ A}

def optimalError (P Q : Law (Pairing n r)) (k : ℕ) : ℝ :=
  ⨅ A : Set ℝ, countError P Q k A

theorem optimal_le (P Q : Law (Pairing n r)) (k : ℕ) (A : Set ℝ) :
    optimalError P Q k ≤ countError P Q k A := by
  refine ciInf_le ⟨0,?_⟩ A
  rintro _ ⟨B,rfl⟩
  exact add_nonneg (event_nonneg _ _) (event_nonneg _ _)

theorem optimal_attained (P Q : Law (Pairing n r)) (k : ℕ) :
    ∃ A : Set ℝ, countError P Q k A = optimalError P Q k := by
  let obs := fun p : Pairing n r => observation p k
  let f := fun A : Set ℝ => obs ⁻¹' A
  let g := fun E : Set (Pairing n r) => eventMass P Eᶜ + eventMass Q E
  let t := (Set.toFinite (Set.range f)).toFinset
  have mem (E) : E ∈ t ↔ E ∈ Set.range f := by simp [t]
  have ht : t.Nonempty := ⟨f ∅,(mem _).mpr (Set.mem_range_self _)⟩
  obtain ⟨E,hE,h⟩ := exists_min_image t g ht
  obtain ⟨A,rfl⟩ := (mem E).mp hE
  refine ⟨A,le_antisymm ?_ (optimal_le _ _ _ _)⟩
  exact le_ciInf (fun B => h (f B) ((mem _).mpr (Set.mem_range_self _)))

theorem partition_mass {X : Type*} (P : Law X) (E : Set X) :
    eventMass P Eᶜ + eventMass P E = 1 := by
  have h := (eventMass_hasSum P Eᶜ).add (eventMass_hasSum P E)
  apply h.unique
  convert P.total using 1
  funext x
  by_cases he : x ∈ E <;> simp [Set.indicator,he]

theorem countError_self (P : Law (Pairing n r)) (k : ℕ) (A : Set ℝ) :
    countError P P k A = 1 := partition_mass P {p | observation p k ∈ A}

theorem optimal_self (P : Law (Pairing n r)) (k : ℕ) : optimalError P P k = 1 := by
  obtain ⟨A,h⟩ := optimal_attained P P k
  rw [← h,countError_self]

/-- This lower bound requires cleanliness through the entire matching order,
including the last order when k is odd. -/
theorem risk_lower {μ ν : Means} {δ η : ℝ} {P Q : Law (Pairing n r)}
    (hr : 3 ≤ r) (hk : k ≤ n) (hm : k/2 ≤ m)
    (hp : NearLaw P (fun p => inventory p m) (productLaw μ m) δ)
    (hq : NearLaw Q (fun p => inventory p m) (productLaw ν m) η) :
    prefixRisk μ ν m - (failClean P k + failClean Q k + δ + η) ≤ optimalError P Q k := by
  refine le_ciInf fun A => sub_le_iff_le_add.mpr ?_
  have H := (overlap_le _ _ (fromCycles n r k m ⁻¹' A)).trans
    (add_le_add (exact_test_bound hr hk hm P Aᶜ hp) (exact_test_bound hr hk hm Q A hq))
  refine H.trans_eq ?_
  change eventMass P {p | observation p k ∉ A} + _ + _ + _ = _
  unfold countError
  ring

/-- The test first decodes m even lengths, then compares the two Poisson
likelihoods. Ties are assigned to the first hypothesis. -/
def region (n r k m : ℕ) (μ ν : Means) : Set ℝ :=
  readCount n r k m ⁻¹' prefer (productLaw μ m) (productLaw ν m)

theorem decoded_risk {μ ν : Means} {δ η : ℝ} {P Q : Law (Pairing n r)}
    (hp : NearLaw P (fun p => readCount n r k m (observation p k)) (productLaw μ m) δ)
    (hq : NearLaw Q (fun p => readCount n r k m (observation p k)) (productLaw ν m) η) :
    |countError P Q k (region n r k m μ ν) - prefixRisk μ ν m| ≤ δ + η := by
  let E := prefer (productLaw μ m) (productLaw ν m)
  unfold prefixRisk
  rw [← overlap_opt]
  unfold countError region
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (hp Eᶜ) (hq E))

end Virial.RandomMatching.Inverse.Noise
