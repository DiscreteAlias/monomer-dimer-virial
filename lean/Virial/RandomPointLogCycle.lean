import Virial.RandomPointLog
import Virial.RandomPointLogRay

/-!
# Logarithm of a clean circuit expansion

Two finite recurrences suffice. Both hypotheses are restricted to
orders through the single requested index.
-/

noncomputable section
open Finset
namespace Virial.RandomMatching

variable {D C : ℕ → ℝ} {a : ℕ → ℕ → ℝ} {j k : ℕ}

theorem PointLog.weighted_sum
    (ha : ∀ d t, 0 < d → d+t ≤ j → C d * D t =
      a d t + if d ≤ t then a d (t-d) else 0) (hk : k ≤ j) :
    (∑ i ∈ range k, ((i : ℝ)+1) *
        (cycleLog C (fun _ => 0) (i+1) * D (k-(i+1)))) =
      ∑ i ∈ range k, ((i : ℝ)+1) * a (i+1) (k-(i+1)) := by
  calc
    _ = ∑ i ∈ range k, ∑ d ∈ range (k+1),
        (d : ℝ) * (PointLog.sign d (i+1) * C d * D (k-(i+1))) := by
      refine sum_congr rfl fun i hi => ?_
      have h : i+1 ≤ k := mem_range.mp hi
      rw [← mul_assoc, ← Nat.cast_succ, PointLog.weight_pad C h, sum_mul]
      exact sum_congr rfl fun _ _ => mul_assoc _ _ _
    _ = ∑ d ∈ range (k+1), (d : ℝ) *
        ∑ i ∈ range k, PointLog.sign d (i+1) * C d * D (k-(i+1)) := by
      rw [sum_comm]
      simp only [mul_sum]
    _ = _ := by
      rw [sum_range_succ', Nat.cast_zero, zero_mul, add_zero]
      refine sum_congr rfl fun i hi => ?_
      have h : i+1 ≤ k := mem_range.mp hi
      rw [PointLog.ray_positive (Nat.succ_pos i) (fun t ht => ha (i+1) t (Nat.succ_pos i) ht) h hk,
        Nat.cast_succ]

theorem logAt_of_circuit_pointing (hD : D 0 = 1) (hC : C 0 = 0)
    (h : ∀ k : ℕ, k ≤ j → (k : ℝ) * D k =
      ∑ i ∈ range k, ((i : ℝ)+1) * a (i+1) (k-(i+1)))
    (ha : ∀ d t, 0 < d → d+t ≤ j → C d * D t =
      a d t + if d ≤ t then a d (t-d) else 0) :
    logAt (PowerSeries.mk D) j = cycleLog C (fun _ => 0) j := by
  refine logAt_of_pointed_through hD ?_ ?_
  · simp [cycleLog, cycleSign, hC]
  · exact fun k hk => (h k hk).trans (PointLog.weighted_sum ha hk).symm

end Virial.RandomMatching
