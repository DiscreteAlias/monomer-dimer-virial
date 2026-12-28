import Virial.RandomVirialSupport

/-!
# The actual atoms of the limiting probability measure

The point masses from stabilized Poisson maxima determine the same
measure as the limiting distribution function. This gives a countable
set of full measure and positive singleton mass above every threshold.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical
namespace Virial.RandomMatching.Inventory

variable {r : ℕ}

def virialPMF (hr : 3 ≤ r) : PMF ℝ :=
  ⟨fun y => ENNReal.ofReal (virialMass r y), by
    have h := virialMass_total hr
    have he := ENNReal.ofReal_tsum_of_nonneg (virialMass_nonneg hr) h.summable
    rw [h.tsum_eq, ENNReal.ofReal_one] at he
    rw [he]
    exact ENNReal.summable.hasSum⟩

theorem virialPMF_Iic (hr : 3 ≤ r) (x : ℝ) :
    (virialPMF hr).toMeasure (Set.Iic x) = ENNReal.ofReal (virialCDF r x) := by
  have h := virialMass_cdf hr x
  have hn (y : ℝ) : (0 : ℝ) ≤ if y ≤ x then virialMass r y else 0 := by
    split
    · exact virialMass_nonneg hr y
    · exact le_rfl
  rw [PMF.toMeasure_apply _ measurableSet_Iic, ← h.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg hn h.summable]
  refine tsum_congr fun y => ?_
  by_cases hy : y ≤ x
  · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hy), if_pos hy]
    rfl
  · rw [Set.indicator_of_notMem (fun h => hy (Set.mem_Iic.mp h)), if_neg hy,
      ENNReal.ofReal_zero]

theorem virialLaw_eq_pmf (hr : 3 ≤ r) :
    virialLaw hr = (virialPMF hr).toMeasure := by
  letI := virialLaw_probability hr
  apply Measure.eq_of_cdf
  rw [virialLaw_cdf]
  refine StieltjesFunction.ext fun x => ?_
  rw [ProbabilityTheory.cdf_eq_real, Measure.real, virialPMF_Iic,
    ENNReal.toReal_ofReal (virialCDF_unit hr x).1]
  rfl

theorem virialLaw_singleton (hr : 3 ≤ r) (x : ℝ) :
    virialLaw hr {x} = ENNReal.ofReal (virialMass r x) := by
  rw [virialLaw_eq_pmf, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
  rfl

/-- The set consists exactly of points with positive singleton mass.
Its closure is not needed. -/
theorem virialLaw_atomic (hr : 3 ≤ r) :
    ∃ S : Set ℝ, S.Countable ∧ virialLaw hr S = 1 ∧
      (∀ y, y ∈ S ↔ 0 < virialLaw hr {y}) ∧
      (∀ y ∈ S, virialFloor r ≤ y ∧ y ∈ virialAtoms r) ∧
      (∀ x : ℝ, ∃ y ∈ S, x < y) := by
  let S := (virialPMF hr).support
  have h (y : ℝ) : y ∈ S ↔ 0 < virialLaw hr {y} := by
    rw [virialLaw_singleton]
    exact (virialPMF hr).mem_support_iff y |>.trans pos_iff_ne_zero.symm
  refine ⟨S, (virialPMF hr).support_countable, ?_, h, ?_, ?_⟩
  · rw [virialLaw_eq_pmf]
    exact ((virialPMF hr).toMeasure_apply_eq_one_iff
      (virialPMF hr).support_countable.measurableSet).mpr (Set.Subset.refl _)
  · intro y hy
    have hp := (h y).mp hy
    rw [virialLaw_singleton, ENNReal.ofReal_pos] at hp
    exact ⟨le_of_not_gt (fun hlt => hp.ne' (virialMass_zero_below hr hlt)),
      virialMass_support hr hp.ne'⟩
  · intro x
    obtain ⟨y,hy,hp⟩ := virialMass_unbounded hr x
    refine ⟨y,(h y).mpr ?_,hy⟩
    rw [virialLaw_singleton]
    exact ENNReal.ofReal_pos.mpr hp

end Virial.RandomMatching.Inventory
