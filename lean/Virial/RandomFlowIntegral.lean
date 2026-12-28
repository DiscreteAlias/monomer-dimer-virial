import Virial.RandomFlowBounds
import Virial.RandomSteinIntegral

/-!
# Integrating the finite-event interpolation

Each coordinate test is a nonsingular integral on the closed unit interval.
All sums interchanged with integration are finite. The mixed bound applies
also when the two coordinates coincide.
-/
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical
namespace Virial.RandomMatching.Stein.Flow

variable {k : ℕ} {a : Fin k → ℝ}

def test (a : Fin k → ℝ) (S : Finset (Counts (Fin k))) (i : Fin k) (x : Counts (Fin k)) : ℝ :=
  ∫ u in (0:ℝ)..1, J a S i x u

def smoothCost (x y : ℝ) : ℝ :=
  6 * Real.log (1 + Real.sqrt x * Real.sqrt y) / (Real.sqrt x * Real.sqrt y)

theorem test_bound (ha : ∀ i, 0 ≤ a i) (S : Finset (Counts (Fin k)))
    (i : Fin k) (x : Counts (Fin k)) : |test a S i x| ≤ 2 := by
  unfold test
  rw [← Real.norm_eq_abs]
  have h : ‖∫ u in (0:ℝ)..1, J a S i x u‖ ≤ (2:ℝ) * |1-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hu
    rw [Real.norm_eq_abs]
    exact J_bound ha hu.1.le hu.2 S i x
  simpa using h

theorem test_smooth (ha : ∀ i, 0 ≤ a i) (S : Finset (Counts (Fin k)))
    (i j : Fin k) (x : Counts (Fin k)) (hi : 0 < a i) (hj : 0 < a j) :
    |test a S i (birth x j) - test a S i x| ≤ smoothCost (a i) (a j) := by
  unfold test
  rw [← intervalIntegral.integral_sub ((J_continuous a S i (birth x j)).intervalIntegrable _ _)
    ((J_continuous a S i x).intervalIntegrable _ _)]
  exact Smoothing.smooth_integral (by positivity : 0 < Real.sqrt (a i) * Real.sqrt (a j))
    _ (fun _ hu hv => J_diff ha hu hv S i j x hi hj)

theorem interpolation (a : Fin k → ℝ) (S : Finset (Counts (Fin k))) (x : Counts (Fin k)) :
    (∑ y ∈ S, Inventory.productMass a y) - (if x ∈ S then 1 else 0) =
      ∑ i, (a i * test a S i x - (x i:ℝ) * test a S i (death x i)) := by
  let f := fun (i : Fin k) (u : ℝ) =>
    a i * J a S i x u - (x i:ℝ) * J a S i (death x i) u
  have hc (i : Fin k) : Continuous (f i) :=
    (continuous_const.mul (J_continuous a S i x)).sub
      (continuous_const.mul (J_continuous a S i (death x i)))
  have hd : ∀ u ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (H a S x) (∑ i, f i u) u :=
    fun u _ => H_deriv a S x u
  have ht : Continuous (fun u => ∑ i, f i u) := continuous_finset_sum _ (fun i _ => hc i)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (ht.intervalIntegrable (μ := volume) 0 1)
  rw [H_one,H_zero,intervalIntegral.integral_finset_sum (f := f)
    (fun i _ => (hc i).intervalIntegrable _ _)] at he
  rw [← he]
  refine sum_congr rfl fun i _ => ?_
  unfold f test
  have ha : Continuous (fun u => a i * J a S i x u) :=
    continuous_const.mul (J_continuous a S i x)
  have hx : Continuous (fun u => (x i:ℝ) * J a S i (death x i) u) :=
    continuous_const.mul (J_continuous a S i (death x i))
  rw [intervalIntegral.integral_sub (ha.intervalIntegrable _ _) (hx.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

end Virial.RandomMatching.Stein.Flow
