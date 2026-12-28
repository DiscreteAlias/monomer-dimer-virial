import Virial.RandomPoissonStream
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Exact variance of centered linear combinations of the Poisson stream

The first two moments follow from the Poisson mass recurrence, including
the zero parameter. Independence then gives the variance of any finite
weighted sum of the centered cycle counts.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
namespace Virial.RandomMatching.Inventory
open Stein.Smoothing

variable {r : ℕ}

theorem poisson_first_mass (a : ℝ) :
    HasSum (fun k : ℕ => mass a k * (k:ℝ)) a := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one,Nat.cast_zero,mul_zero,sub_zero,Nat.cast_add,Nat.cast_one]
  have h := (mass_total a).mul_left a
  rw [mul_one] at h
  convert h using 1
  funext k
  rw [mul_comm,mass_step]

theorem poisson_second_mass (a : ℝ) :
    HasSum (fun k : ℕ => mass a k * (k:ℝ)^2) (a^2+a) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,
    sub_zero,Nat.cast_add,Nat.cast_one]
  have h := ((poisson_first_mass a).add (mass_total a)).mul_left a
  rw [show a * (a+1) = a^2+a by ring] at h
  convert h using 1
  funext k
  change mass a (k+1) * ((k:ℝ)+1)^2 = a * (mass a k * (k:ℝ) + mass a k)
  linear_combination ((k:ℝ)+1) * mass_step a k

theorem streamCoordinate_memLp (hr : 3 ≤ r) (j : ℕ) :
    MemLp (fun k : ℕ => (k:ℝ)) 2 (streamCoordinate hr j).toMeasure := by
  have hm := measurable_of_countable (fun k : ℕ => (k:ℝ))
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  refine ⟨(measurable_of_countable (fun k : ℕ => (k:ℝ)^2)).aestronglyMeasurable,?_⟩
  have hp (k : ℕ) : 0 ≤ mass (parameter r j) k := mass_nonneg (parameter_nonneg hr j) _
  have hn (k : ℕ) : 0 ≤ mass (parameter r j) k * (k:ℝ)^2 :=
    mul_nonneg (hp k) (sq_nonneg _)
  have h := poisson_second_mass (parameter r j)
  have he : (∑' k : ℕ, ENNReal.ofReal ((k:ℝ)^2) * (streamCoordinate hr j).toMeasure {k}) =
      ENNReal.ofReal ((parameter r j)^2 + parameter r j) := by
    rw [← h.tsum_eq,ENNReal.ofReal_tsum_of_nonneg hn h.summable]
    refine tsum_congr fun k => ?_
    rw [mul_comm,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      ENNReal.ofReal_mul (hp k)]
    rfl
  have hh : (0 : ℕ → ℝ) ≤ᵐ[(streamCoordinate hr j).toMeasure] (fun k => (k:ℝ)^2) :=
    Filter.Eventually.of_forall fun _ => sq_nonneg _
  rw [hasFiniteIntegral_iff_ofReal hh,lintegral_countable',he]
  exact ENNReal.ofReal_lt_top

theorem streamCoordinate_mean (hr : 3 ≤ r) (j : ℕ) :
    (∫ k : ℕ, (k:ℝ) ∂(streamCoordinate hr j).toMeasure) = parameter r j := by
  rw [PMF.integral_eq_tsum _ _ ((streamCoordinate_memLp hr j).integrable one_le_two),
    ← (poisson_first_mass (parameter r j)).tsum_eq]
  refine tsum_congr fun k => ?_
  change (ENNReal.ofReal (mass (parameter r j) k)).toReal * (k:ℝ) = _
  rw [ENNReal.toReal_ofReal (mass_nonneg (parameter_nonneg hr j) k)]

theorem streamCoordinate_variance (hr : 3 ≤ r) (j : ℕ) :
    variance (fun k : ℕ => (k:ℝ)) (streamCoordinate hr j).toMeasure = parameter r j := by
  have hx := streamCoordinate_memLp hr j
  have hs := (memLp_two_iff_integrable_sq hx.aestronglyMeasurable).mp hx
  have he : (∫ k : ℕ, (k:ℝ)^2 ∂(streamCoordinate hr j).toMeasure) =
      parameter r j ^ 2 + parameter r j := by
    rw [PMF.integral_eq_tsum _ _ hs, ← (poisson_second_mass (parameter r j)).tsum_eq]
    refine tsum_congr fun k => ?_
    change (ENNReal.ofReal (mass (parameter r j) k)).toReal * (k:ℝ)^2 = _
    rw [ENNReal.toReal_ofReal (mass_nonneg (parameter_nonneg hr j) k)]
  rw [variance_eq_sub hx]
  change (∫ k : ℕ, (k:ℝ)^2 ∂(streamCoordinate hr j).toMeasure) -
    (∫ k : ℕ, (k:ℝ) ∂(streamCoordinate hr j).toMeasure)^2 = _
  rw [he,streamCoordinate_mean hr j]
  ring

theorem stream_preserving (hr : 3 ≤ r) (j : ℕ) :
    MeasurePreserving (fun z : ℕ → ℕ => z j) (stream hr) (streamCoordinate hr j).toMeasure :=
  ⟨measurable_pi_apply j,stream_marginal hr j⟩

theorem stream_memLp (hr : 3 ≤ r) (j : ℕ) :
    MemLp (fun z : ℕ → ℕ => (z j:ℝ)) 2 (stream hr) :=
  (streamCoordinate_memLp hr j).comp_measurePreserving (stream_preserving hr j)

theorem stream_coordinate_variance (hr : 3 ≤ r) (j : ℕ) :
    variance (fun z : ℕ → ℕ => (z j:ℝ)) (stream hr) = parameter r j :=
  ((stream_preserving hr j).variance_fun_comp
    (measurable_of_countable (fun k : ℕ => (k:ℝ))).aemeasurable).trans
    (streamCoordinate_variance hr j)

theorem stream_variance (hr : 3 ≤ r) (k : ℕ) (w : ℕ → ℝ) :
    ProbabilityTheory.variance (fun z : ℕ → ℕ =>
      ∑ j ∈ Finset.range (k+1), w j * ((z j:ℝ)-parameter r j)) (stream hr) =
      ∑ j ∈ Finset.range (k+1), w j ^ 2 * parameter r j := by
  letI := stream_probability hr
  let X := fun j (z : ℕ → ℕ) => w j * ((z j:ℝ)-parameter r j)
  have hx (j : ℕ) : MemLp (X j) 2 (stream hr) :=
    ((stream_memLp hr j).sub (memLp_const (parameter r j))).const_mul (w j)
  have hi {i j : ℕ} (h : i ≠ j) : IndepFun (X i) (X j) (stream hr) :=
    ((stream_independent hr).indepFun h).comp
      (measurable_of_countable (fun x : ℕ => w i * ((x:ℝ)-parameter r i)))
      (measurable_of_countable (fun x : ℕ => w j * ((x:ℝ)-parameter r j)))
  have hd : Set.Pairwise (↑(Finset.range (k+1)) : Set ℕ)
      (fun i j => IndepFun (X i) (X j) (stream hr)) := by
    intro i _ j _ hij
    exact hi hij
  have he : (fun z : ℕ → ℕ => ∑ j ∈ Finset.range (k+1), w j * ((z j:ℝ)-parameter r j)) =
      ∑ j ∈ Finset.range (k+1), X j := by
    funext z
    simp only [Finset.sum_apply,X]
  rw [he,IndepFun.variance_sum (X := X) (s := Finset.range (k+1)) (fun j _ => hx j) hd]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold X
  rw [variance_const_mul,variance_sub_const (stream_memLp hr j).aestronglyMeasurable,
    stream_coordinate_variance hr j]

end Virial.RandomMatching.Inventory
