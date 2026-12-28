import Virial.RandomFlowIntegral
import Virial.RandomFullRate

/-!
# Averaging the interpolation against a uniform pairing

The mixed-difference cost is charged to the averaged discrepancy rather
than to a worst-case prescription. Coordinates of zero target mean vanish
before any division, including in the vector after the forced deletion.
-/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Stein.Flow
open Inventory

variable {n r m : ℕ}

private theorem avg_abs_le (f : Pairing n r → ℝ) :
    |pairAvg f| ≤ pairAvg (fun p => |f p|) := by
  unfold pairAvg
  rw [abs_div, abs_of_pos (pairCard_pos n r)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (pairCard_pos n r).le

def rateVector (r m : ℕ) : Fin (m+1) → ℝ := fun i => rawParameter r i.val

theorem rateVector_nonneg (hr : 3 ≤ r) (i : Fin (m+1)) : 0 ≤ rateVector r m i := by
  by_cases h : Scalar.active i.val
  · exact zero_le_one.trans (Scalar.active_mean hr h)
  · exact (Scalar.inactive_mean r h).ge

private def keep (x : Counts (Fin (m+1))) : Counts (Fin (m+1)) :=
  fun j => if Scalar.active j.val then x j else 0

private theorem keep_count (m : ℕ) (p : Pairing n r) :
    keep (counts (circuitPatterns n r m) p) = counts (circuitPatterns n r m) p := by
  funext j
  by_cases h : Scalar.active j.val
  · simp [keep,h]
  · simp [keep,h,circuitPatterns_counts,Scalar.inactive_observed j h]

private theorem keep_moved (i : Fin (m+1)) (w : Prescription n r) (p : Pairing n r) :
    keep (moved (circuitPatterns n r m) i w p) = moved (circuitPatterns n r m) i w p := by
  funext j
  by_cases h : Scalar.active j.val
  · simp [keep,h]
  · by_cases he : j = i
    · subst j
      simp [keep,h,moved,death,putAt,circuitPatterns_counts,Scalar.inactive_observed i h]
    · simp [keep,h,moved,death,putAt,he,circuitPatterns_counts,Scalar.inactive_observed j h]

private theorem path_bound (hr : 3 ≤ r) (S : Finset (Vector m))
    (i : Fin (m+1)) (hi : Scalar.active i.val) (w : Prescription n r) (p : Pairing n r) :
    let G := circuitPatterns n r m
    let a := rateVector r m
    |test a S i (counts G p) - test a S i (moved G i w p)| ≤
      ∑ j, smoothCost (a i) (a j) * |(counts G p j:ℝ) - moved G i w p j| := by
  intro G a
  let f := fun x => test a S i (keep x)
  have hstep (j : Fin (m+1)) (x : Vector m) :
      |f (birth x j) - f x| ≤ smoothCost (a i) (a j) := by
    by_cases hj : Scalar.active j.val
    · have he : keep (birth x j) = birth (keep x) j := by
        funext k
        by_cases h : k = j
        · subst k
          simp [keep,hj,birth,putAt]
        · simp [keep,h,birth,putAt]
      unfold f
      rw [he]
      exact test_smooth (rateVector_nonneg hr) S i j _
        (zero_lt_one.trans_le (Scalar.active_mean hr hi))
        (zero_lt_one.trans_le (Scalar.active_mean hr hj))
    · have he : keep (birth x j) = keep x := by
        funext k
        by_cases h : k = j
        · subst k
          simp [keep,hj]
        · simp [keep,h,birth,putAt]
      have hz : a j = 0 := Scalar.inactive_mean r hj
      simp [f,he,hz,smoothCost]
  simpa only [f,G,keep_count,keep_moved] using
    coordinate_path f (fun j => smoothCost (a i) (a j)) hstep (counts G p) (moved G i w p)

private theorem weighted_change (hr : 3 ≤ r) (S : Finset (Vector m))
    (i : Fin (m+1)) (hi : Scalar.active i.val) (w : Prescription n r) :
    let G := circuitPatterns n r m
    let a := rateVector r m
    |pairAvg (fun p => test a S i (counts G p) - test a S i (moved G i w p))| ≤
      ∑ j, smoothCost (a i) (a j) *
        pairAvg (fun p => |(counts G p j:ℝ) - moved G i w p j|) := by
  intro G a
  refine (avg_abs_le _).trans ((pairAvg_mono (fun p => path_bound hr S i hi w p)).trans_eq ?_)
  rw [pairAvg_sum univ (fun j (p : Pairing n r) =>
    smoothCost (a i) (a j) * |(counts G p j:ℝ) - moved G i w p j|)]
  exact sum_congr rfl fun _ _ => pairAvg_mul _ _

theorem coordinate_comparison (hr : 3 ≤ r) (n : ℕ) (S : Finset (Vector m))
    (i : Fin (m+1)) :
    let G := circuitPatterns n r m
    let a := rateVector r m
    |pairAvg (fun p => a i * test a S i (counts G p) -
      (counts G p i:ℝ) * test a S i (death (counts G p) i))| ≤
      2 * |a i - means G i| + ∑ j, smoothCost (a i) (a j) * meanChange n r i j := by
  intro G a
  by_cases hi : Scalar.active i.val
  · let f := test a S i
    let P := fun w : Prescription n r => pairingFraction n r (Forcing.Fits w)
    let X := fun p => f (counts G p)
    have hx : |pairAvg X| ≤ 2 := by
      refine (avg_abs_le X).trans ?_
      exact (pairAvg_mono (g := fun _ => 2)
        (fun p => test_bound (rateVector_nonneg hr) S i (counts G p))).trans_eq
          (pairAvg_const _ _ _)
    have he : pairAvg (fun p => a i * X p - (counts G p i:ℝ) * f (death (counts G p) i)) =
        (a i - means G i) * pairAvg X +
        ∑ w ∈ G i, P w * pairAvg (fun p => X p - f (moved G i w p)) := by
      rw [pairAvg_sub,pairAvg_mul,count_size_bias G i (fun p => f (death (counts G p) i))]
      have hh : (∑ w ∈ G i, P w * pairAvg (fun p => X p - f (moved G i w p))) =
          means G i * pairAvg X - ∑ w ∈ G i, P w * pairAvg (fun p => f (moved G i w p)) := by
        rw [means,sum_mul,← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by simp only [pairAvg_sub,mul_sub,P]
      rw [hh]
      unfold P moved
      ring
    refine le_trans (le_of_eq (congrArg abs he)) ((abs_add_le _ _).trans (add_le_add ?_ ?_))
    · rw [abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    · refine (abs_sum_le_sum_abs _ _).trans ?_
      unfold meanChange
      simp only [mul_sum]
      rw [sum_comm (s := univ)]
      refine sum_le_sum fun w hw => ?_
      have hw' : 0 ≤ P w := by
        unfold P pairingFraction
        exact div_nonneg (Nat.cast_nonneg _) (pairCard_pos n r).le
      rw [abs_mul,abs_of_nonneg hw']
      refine (mul_le_mul_of_nonneg_left (weighted_change hr S i hi w) hw').trans_eq ?_
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · have hz : a i = 0 := Scalar.inactive_mean r hi
    have hz' (p : Pairing n r) : counts G p i = 0 := by
      rw [show G = circuitPatterns n r m from rfl,circuitPatterns_counts]
      exact Scalar.inactive_observed i hi p
    simp only [hz,hz',Nat.cast_zero,zero_mul,sub_zero,pairAvg_const]
    simp [smoothCost]

theorem finite_comparison (hr : 3 ≤ r) (n : ℕ) (S : Finset (Vector m)) :
    |pairingFraction n r (fun p => observed m p ∈ S) -
      ∑ y ∈ S, rawPoisson r m y| ≤ totalRate n r m := by
  let G := circuitPatterns n r m
  let a := rateVector r m
  let f := fun (i : Fin (m+1)) (p : Pairing n r) => a i * test a S i (counts G p) -
      (counts G p i:ℝ) * test a S i (death (counts G p) i)
  have h (p : Pairing n r) : ∑ i, f i p =
      (∑ y ∈ S, rawPoisson r m y) - (if observed m p ∈ S then 1 else 0) := by
    have hh := (interpolation a S (counts G p)).symm
    rw [show counts G p = observed m p from circuitPatterns_counts m p] at hh
    unfold f G
    simp only [circuitPatterns_counts]
    exact hh
  have he : pairAvg (fun p => ∑ i, f i p) = (∑ y ∈ S, rawPoisson r m y) -
      pairingFraction n r (fun p => observed m p ∈ S) := by
    simp_rw [h]
    rw [pairAvg_sub,pairAvg_const]
    have hc : (univ : Finset (Pairing n r)).filter (fun p => observed m p ∈ S) =
        eventSet univ (fun p => observed m p ∈ S) := by
      ext p
      simp [eventSet]
    unfold pairAvg pairingFraction
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,hc]
  rw [abs_sub_comm, ← he, pairAvg_sum univ f]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => coordinate_comparison hr n S i)

end Virial.RandomMatching.Stein.Flow
