import Virial.RandomScalarSwitch

/-!
# Scalar Poisson comparison from forced prescriptions

The discrepancy is averaged over the prescribed cycles with their exact
occurrence probabilities. A bound uniform in the prescribed cycle is optional.
The mean error uses the actual target parameter in each coordinate.
-/

noncomputable section
open Finset
open scoped Classical

namespace Virial.RandomMatching.Stein.Scalar
open Inventory

variable {n r k m : ℕ}

def averaged (G : Patterns n r (Fin k)) (i : Fin k) : ℝ :=
  ∑ s ∈ G i, pairingFraction n r (Forcing.Fits s) *
    ∑ j, pairAvg (fun p => |(counts G p j : ℝ) - moved G i s p j|)

private theorem fits_nonneg (s : Prescription n r) :
    0 ≤ pairingFraction n r (Forcing.Fits s) := by
  unfold pairingFraction
  exact div_nonneg (Nat.cast_nonneg _) (pairCard_pos n r).le

theorem averaged_nonneg (G : Patterns n r (Fin k)) (i : Fin k) : 0 ≤ averaged G i :=
  sum_nonneg fun s _ => mul_nonneg (fits_nonneg s)
    (sum_nonneg fun _ _ => pairAvg_nonneg fun _ => abs_nonneg _)

theorem averaged_le (G : Patterns n r (Fin k)) (D : Fin k → Fin k → ℝ)
    (hd : Discrepancies G D) (i : Fin k) : averaged G i ≤ means G i * ∑ j, D i j := by
  rw [averaged, means, sum_mul]
  exact sum_le_sum fun s hs => mul_le_mul_of_nonneg_left
    (sum_le_sum fun j _ => hd i s hs j) (fits_nonneg s)

private theorem birth_after_death (v : Counts (Fin k)) (i : Fin k) (hi : v i ≠ 0) :
    birth (death v i) i = v := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [birth, death, putAt, if_true]
    omega
  · simp [birth, death, putAt, h]

/-- A zero factor handles the boundary without assuming that every candidate
prescription is consistent. -/
theorem size_bias_moved (G : Patterns n r (Fin k)) (i : Fin k)
    (f : Counts (Fin k) → ℝ) :
    pairAvg (fun p => (counts G p i : ℝ) * f (counts G p)) =
      ∑ s ∈ G i, pairingFraction n r (Forcing.Fits s) *
        pairAvg (fun p => f (birth (moved G i s p) i)) := by
  have h (v : Counts (Fin k)) :
      (v i : ℝ) * f v = (v i : ℝ) * f (birth (death v i) i) := by
    by_cases hv : v i = 0
    · simp [hv]
    · rw [birth_after_death v i hv]
  have he : (fun p => (counts G p i : ℝ) * f (counts G p)) =
      fun p => (counts G p i : ℝ) * f (birth (death (counts G p) i) i) :=
    funext fun p => h (counts G p)
  rw [he]
  exact count_size_bias G i (fun p => f (birth (death (counts G p) i) i))

private theorem change_bound (G : Patterns n r (Fin k)) (i : Fin k)
    (s : Prescription n r) (f : Counts (Fin k) → ℝ) {R : ℝ}
    (hf : ∀ x, |f x| ≤ R) :
    |pairAvg (fun p => f (birth (counts G p) i)) -
      pairAvg (fun p => f (birth (moved G i s p) i))| ≤
      2 * R * ∑ j, pairAvg (fun p => |(counts G p j : ℝ) - moved G i s p j|) := by
  have hb (j : Fin k) (x : Counts (Fin k)) :
      |f (birth (birth x j) i) - f (birth x i)| ≤ 2 * R := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hf _) (hf _))
  rw [← pairAvg_sub]
  refine (pairAvg_abs _).trans ?_
  calc
    _ ≤ pairAvg (fun p => ∑ j, 2 * R * |(counts G p j : ℝ) - moved G i s p j|) :=
      pairAvg_mono fun p => coordinate_path (fun x => f (birth x i)) (fun _ => 2 * R)
        hb (counts G p) (moved G i s p)
    _ = _ := by
      rw [pairAvg_sum univ (fun j (p : Pairing n r) =>
        2 * R * |(counts G p j : ℝ) - moved G i s p j|), mul_sum]
      exact sum_congr rfl fun _ _ => pairAvg_mul _ _

theorem centered_bound (G : Patterns n r (Fin k)) (i : Fin k)
    (f : Counts (Fin k) → ℝ) {R : ℝ} (hf : ∀ x, |f x| ≤ R) :
    |means G i * pairAvg (fun p => f (birth (counts G p) i)) -
      pairAvg (fun p => (counts G p i : ℝ) * f (counts G p))| ≤
      2 * R * averaged G i := by
  rw [size_bias_moved, means, sum_mul, ← sum_sub_distrib, averaged, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro s _
  rw [← mul_sub, abs_mul, abs_of_nonneg (fits_nonneg s), mul_left_comm (2 * R)]
  exact mul_le_mul_of_nonneg_left (change_bound G i s f hf) (fits_nonneg s)

theorem redraw_of_averaged (G : Patterns n r (Fin k)) (i : Fin k)
    {a : ℝ} (ha : 1 ≤ a) :
    Redraw pairWeight (counts G) i a
      ((6 / Real.sqrt a) * (|a - means G i| + 2 * averaged G i)) := by
  apply redraw_of_test ha
  intro f hf
  let b := pairAvg (fun p => f (birth (counts G p) i))
  have hb : |b| ≤ 6 / Real.sqrt a := by
    refine (pairAvg_abs (fun p => f (birth (counts G p) i))).trans ?_
    exact (pairAvg_mono (fun p => hf (birth (counts G p) i))).trans_eq
      (pairAvg_const n r _)
  rw [pairAvg_sub, pairAvg_mul]
  refine (abs_sub_le _ (means G i * b) _).trans ?_
  have he : |a * b - means G i * b| ≤ |a - means G i| * (6 / Real.sqrt a) := by
    rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  exact (add_le_add he (centered_bound G i f hf)).trans_eq (by ring)

/-- Direct error for the pairing law. No independent Poisson approximation
or regularity of a multivariate Stein solution is assumed. -/
theorem rawBound_of_averaged (hr : 3 ≤ r) (G : Patterns n r (Fin (m+1)))
    (hG : ∀ p, counts G p = observed m p) :
    RawBound n r m (∑ i, (6 / Real.sqrt (rawParameter r i.val)) *
      (|rawParameter r i.val - means G i| + 2 * averaged G i)) := by
  apply rawBound_of_redraw hr
  · intro i h
    rw [inactive_mean r h]
    simp
  · intro i h
    rw [← show counts G = @observed n r m from funext hG]
    exact redraw_of_averaged G i (active_mean hr h)

/-- Uniform discrepancy bounds imply the averaged version. -/
theorem rawBound_of_discrepancy (hr : 3 ≤ r) (G : Patterns n r (Fin (m+1)))
    (hG : ∀ p, counts G p = observed m p)
    (D : Fin (m+1) → Fin (m+1) → ℝ) (hd : Discrepancies G D) :
    RawBound n r m (∑ i, (6 / Real.sqrt (rawParameter r i.val)) *
      (|rawParameter r i.val - means G i| + 2 * (means G i * ∑ j, D i j))) := by
  intro P
  refine (rawBound_of_averaged hr G hG P).trans (sum_le_sum ?_)
  intro i _
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (averaged_le G D hd i) (by norm_num)))
    (by positivity)

end Virial.RandomMatching.Stein.Scalar
