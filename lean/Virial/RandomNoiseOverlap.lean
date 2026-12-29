import Virial.RandomSingleTesting

/-! Exact sum of testing errors for finite prefixes of the Poisson experiment.
The minimum is pointwise, including at zero rates. Projection onto the
first m coordinates makes the sequence of overlaps nonincreasing. -/
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation

variable {X : Type*} {m : ℕ}

def overlap (p q : Law X) : ℝ := ∑' x, min (p.mass x) (q.mass x)

theorem overlap_sum (p q : Law X) :
    HasSum (fun x => min (p.mass x) (q.mass x))
      (eventMass p (prefer p q)ᶜ + eventMass q (prefer p q)) := by
  have h := (eventMass_hasSum p (prefer p q)ᶜ).add (eventMass_hasSum q (prefer p q))
  convert h using 1
  funext x
  by_cases hx : x ∈ prefer p q
  · rw [Set.indicator_of_notMem (show x ∉ (prefer p q)ᶜ from fun he => he hx),
      Set.indicator_of_mem hx, zero_add]
    exact min_eq_right (show q.mass x ≤ p.mass x from hx)
  · rw [Set.indicator_of_mem (show x ∈ (prefer p q)ᶜ from hx), Set.indicator_of_notMem hx,
      add_zero]
    exact min_eq_left (le_of_not_ge (show ¬ q.mass x ≤ p.mass x from hx))

theorem overlap_opt (p q : Law X) :
    eventMass p (prefer p q)ᶜ + eventMass q (prefer p q) = overlap p q :=
  (overlap_sum p q).tsum_eq.symm

theorem overlap_le (p q : Law X) (E : Set X) :
    overlap p q ≤ eventMass p Eᶜ + eventMass q E := by
  rw [← overlap_opt]
  refine hasSum_le ?_ (overlap_sum p q) ((eventMass_hasSum _ _).add (eventMass_hasSum _ _))
  intro x
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_notMem (show x ∉ Eᶜ from fun he => he hx),
      Set.indicator_of_mem hx, zero_add]
    exact min_le_right _ _
  · rw [Set.indicator_of_mem (show x ∈ Eᶜ from hx), Set.indicator_of_notMem hx, add_zero]
    exact min_le_left _ _

theorem overlap_self (p : Law X) : overlap p p = 1 := by
  simpa only [overlap,min_self] using p.total.tsum_eq

theorem overlap_nonneg (p q : Law X) : 0 ≤ overlap p q :=
  tsum_nonneg (fun x => le_min (p.nonneg x) (q.nonneg x))

theorem overlap_affinity (p q : Law X) : overlap p q ≤ affinity p q :=
  (overlap_opt p q).symm.le.trans (prefer_bound p q)

def trim (v : Fin (m+1) → ℕ) : Fin m → ℕ := fun i => v i.castSucc

theorem prefix_event (μ : Means) (E : Set (Fin m → ℕ)) :
    eventMass (productLaw μ (m+1)) (trim ⁻¹' E) = eventMass (productLaw μ m) E := by
  let p := productLaw μ m
  have hx := eventMass_hasSum p E
  have hy := Stein.Smoothing.mass_total (μ.rate m)
  have ht := hx.mul hy (hx.summable.mul_of_nonneg hy.summable
    (fun v => Set.indicator_nonneg (fun _ _ => p.nonneg _) v)
    (Stein.Smoothing.mass_nonneg (μ.nonneg m)))
  rw [mul_one] at ht
  let e : (Fin m → ℕ) × ℕ ≃ (Fin (m+1) → ℕ) :=
    (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => ℕ))
  apply HasSum.unique (eventMass_hasSum _ _)
  rw [← e.hasSum_iff]
  have he (v : (Fin m → ℕ) × ℕ) : trim (e v) = v.1 := by
    funext i
    change (Fin.snoc (α := fun _ : Fin (m+1) => ℕ) v.1 v.2 : Fin (m+1) → ℕ) i.castSucc = _
    simp
  have hm (v : (Fin m → ℕ) × ℕ) : (productLaw μ (m+1)).mass (e v) =
      p.mass v.1 * Stein.Smoothing.mass (μ.rate m) v.2 := by
    change (∏ i : Fin (m+1), Stein.Smoothing.mass (μ.rate i.val)
      ((Fin.snoc (α := fun _ : Fin (m+1) => ℕ) v.1 v.2 : Fin (m+1) → ℕ) i)) = _
    rw [Fin.prod_univ_castSucc]
    simp [p,productLaw,Inventory.productMass]
  convert ht using 1
  funext v
  by_cases h : v.1 ∈ E <;> simp [Function.comp,Set.indicator,he,hm,h]

def prefixRisk (μ ν : Means) (m : ℕ) :=
  overlap (productLaw μ m) (productLaw ν m)

/-- Infimum of sums of the smaller masses on the finite cycle inventories. -/
def limitRisk (μ ν : Means) : ℝ := ⨅ m, prefixRisk μ ν m

theorem prefix_anti (μ ν : Means) : Antitone (prefixRisk μ ν) := by
  refine antitone_nat_of_succ_le fun m => ?_
  let E := prefer (productLaw μ m) (productLaw ν m)
  refine (overlap_le _ _ (trim ⁻¹' E)).trans_eq ?_
  rw [← Set.preimage_compl, prefix_event, prefix_event]
  exact overlap_opt _ _

theorem prefix_bounded (μ ν : Means) : BddBelow (Set.range (prefixRisk μ ν)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨m,rfl⟩
  exact overlap_nonneg _ _

theorem limit_le_prefix (μ ν : Means) (m : ℕ) : limitRisk μ ν ≤ prefixRisk μ ν m :=
  ciInf_le (prefix_bounded μ ν) m

theorem prefix_limit (μ ν : Means) : Tendsto (prefixRisk μ ν) atTop (𝓝 (limitRisk μ ν)) :=
  tendsto_atTop_ciInf (prefix_anti μ ν) (prefix_bounded μ ν)

theorem limit_self (μ : Means) : limitRisk μ μ = 1 := by
  simp [limitRisk,prefixRisk,overlap_self]

end Virial.RandomMatching.Inverse.Noise
