import Virial.RandomSimpleCycles

/-!
# Edge lengths and the half-length convention

For a simple bipartite graph the coordinates at 0, 1, 2 and at odd
lengths are deterministic. Projecting to the half-lengths 2,...,⌊m/2⌋
is injective on the support. The product masses match exactly.
-/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Inventory
open Stein.Smoothing

variable {m n r : ℕ}

abbrev HalfIndex (m : ℕ) := {k : Fin (m/2+1) // 2 ≤ k.val}
abbrev HalfCounts (m : ℕ) := HalfIndex m → ℕ

def edgeIndex (k : HalfIndex m) : Fin (m+1) :=
  ⟨2*k.val.val, by have := k.val.isLt; omega⟩

def halves (v : Vector m) : HalfCounts m := fun k => v (edgeIndex k)

def supported (v : Vector m) : Prop :=
  ∀ i : Fin (m+1), ¬ (4 ≤ i.val ∧ Even i.val) → v i = 0

theorem edgeIndex_range (i : Fin (m+1)) :
    (∃ k : HalfIndex m, edgeIndex k = i) ↔ 4 ≤ i.val ∧ Even i.val := by
  constructor
  · rintro ⟨k,rfl⟩
    have := k.property
    exact ⟨by simp only [edgeIndex]; omega, ⟨k.val.val,by simp [edgeIndex,two_mul]⟩⟩
  · rintro ⟨h, k, hk⟩
    refine ⟨⟨⟨k,by omega⟩, by change 2 ≤ k; omega⟩, Fin.ext ?_⟩
    change 2*k = i.val
    omega

theorem halves_injective : Set.InjOn (@halves m) {v | supported v} := by
  intro v hv w hw he
  funext i
  by_cases h : 4 ≤ i.val ∧ Even i.val
  · obtain ⟨k,rfl⟩ := (edgeIndex_range i).mpr h
    exact congrFun he k
  · exact (hv i h).trans (hw i h).symm

/-- The parameters in the balanced degree-r specialization of the
half-length convention, with both factors of (r-1)^k shown. -/
def halfMass (r m : ℕ) (v : HalfCounts m) : ℝ :=
  ∏ k : HalfIndex m, mass ((((r:ℝ)-1)^k.val.val * ((r:ℝ)-1)^k.val.val) /
    (2 * (k.val.val:ℝ))) (v k)

theorem halfMass_halves (r : ℕ) {v : Vector m} (hv : supported v) :
    halfMass r m (halves v) = poisson r m v := by
  let D := univ.filter (fun i : Fin (m+1) => 4 ≤ i.val ∧ Even i.val)
  let f := fun i : Fin (m+1) => mass (parameter r i.val) (v i)
  have hprod : (∏ i ∈ D, f i) = poisson r m v := by
    change (∏ i ∈ D, f i) = ∏ i, f i
    apply prod_subset (subset_univ D)
    intro i _ hi
    have h : ¬ (4 ≤ i.val ∧ Even i.val) :=
      fun hh => hi (mem_filter.mpr ⟨mem_univ _,hh⟩)
    simp [f,parameter,h,hv i h,mass]
  rw [← hprod, halfMass]
  apply prod_bij (fun k _ => edgeIndex k)
  · intro k _
    exact mem_filter.mpr ⟨mem_univ _,(edgeIndex_range _).mp ⟨k,rfl⟩⟩
  · intro k _ l _ he
    have he' : 2*k.val.val = 2*l.val.val := congrArg Fin.val he
    exact Subtype.ext (Fin.ext (by omega))
  · intro i hi
    obtain ⟨k,hk⟩ := (edgeIndex_range i).mpr (mem_filter.mp hi).2
    exact ⟨k,mem_univ _,hk⟩
  · intro k _
    have hk := (edgeIndex_range (edgeIndex k)).mp ⟨k,rfl⟩
    unfold f
    rw [parameter, if_pos hk]
    simp only [halves,edgeIndex,two_mul,pow_add,Nat.cast_add]

/-- A one-sided finite-event consequence of the half-length TV estimate.
No estimate is postulated by this definition. -/
def HalfBound (n r m : ℕ) (ε : ℝ) : Prop :=
  ∀ S : Finset (HalfCounts m),
    fraction n r (fun A => halves (graphObserved m A) ∈ S) -
      ∑ v ∈ S, halfMass r m v ≤ ε

theorem graphBound_of_half (hr : 3 ≤ r) {ε : ℝ} (ht : HalfBound n r m ε) :
    GraphCountBound n r m ε := by
  intro S
  let D := S.filter supported
  have hd : Set.InjOn (@halves m) (D : Set (Vector m)) :=
    halves_injective.mono (fun _ hv => (mem_filter.mp hv).2)
  have h₁ : fraction n r (fun A => graphObserved m A ∈ S) ≤
      fraction n r (fun A => halves (graphObserved m A) ∈ D.image halves) := by
    apply fraction_mono
    intro A _ hA
    apply mem_image_of_mem
    exact mem_filter.mpr ⟨hA,graphObserved_zero A⟩
  have h₂ : (∑ z ∈ D.image halves, halfMass r m z) ≤ ∑ v ∈ S, poisson r m v := by
    rw [sum_image hd]
    calc
      _ = ∑ v ∈ D, poisson r m v :=
        sum_congr rfl (fun _ hv => halfMass_halves r (mem_filter.mp hv).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => poisson_nonneg hr _)
  exact (sub_le_sub h₁ h₂).trans (ht _)

theorem countBound_of_half (hr : 3 ≤ r) (hn : r ≤ n) {ε : ℝ} (ht : HalfBound n r m ε) :
    CountBound n r m ε :=
  countBound_of_graph hn (graphBound_of_half hr ht)

end Virial.RandomMatching.Inventory
