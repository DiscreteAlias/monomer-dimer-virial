import Virial.RandomConnectedRemainder

/-!
# One physical coordinate of the marked comparison

The test depends on the graph through arbitrary extra observables. Charge
their entire change first. At the frozen test the signed drift is summed
over every prescription, before applying the absolute value. We use the
death minus birth sign convention.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

variable {n r m : ℕ} {P : Law (Pairing n r)} {A : ℝ}

def signedDrift (P : Law (Pairing n r)) (i j : Fin m) (p : Pairing n r) :=
  ∑ a ∈ words n r i, prob P a * jump i j a p

def excess (P : Law (Pairing n r)) (i j : Fin m) :=
  expectation P (fun p => (Lift.counts p m i : ℝ) * Lift.counts p m j) -
    Lift.mean P i * Lift.mean P j - Lift.mean P i * (if j = i then 1 else 0)

theorem drift_mean (hP : Blocks P A) (i j : Fin m) :
    expectation P (signedDrift P i j) = excess P i j := by
  rw [excess,← jump_covariance hP]
  simp only [expectation,signedDrift,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  exact sum_congr rfl fun p _ => by ring

def generator (P : Law (Pairing n r)) (i : Fin m)
    (f : Pairing n r → (Fin m → ℕ) → ℝ) :=
  expectation P (fun p => (Lift.counts p m i:ℝ) * f p (death (Lift.counts p m) i)) -
    Lift.mean P i * expectation P (fun p => f p (Lift.counts p m))

def markCost (i : Fin m) (a : Prescription n r)
    (f : Pairing n r → (Fin m → ℕ) → ℝ) (p : Pairing n r) :=
  |f (force a p) (death (Lift.counts (force a p) m) i) -
    f p (death (Lift.counts (force a p) m) i)|

def slope (f : Pairing n r → (Fin m → ℕ) → ℝ) (j : Fin m) (p : Pairing n r) :=
  diff (f p) j (Lift.counts p m)

theorem generator_split (hP : Blocks P A) (i : Fin m)
    (f : Pairing n r → (Fin m → ℕ) → ℝ) :
    |generator P i f - ∑ j, expectation P (fun p => signedDrift P i j p * slope f j p)| ≤
      (∑ a ∈ words n r i, prob P a * expectation P (markCost i a f)) +
      (∑ a ∈ words n r i, prob P a * expectation P (remainder i a f)) := by
  let D := fun a (p : Pairing n r) => ∑ j, jump i j a p * slope f j p
  have he : (∑ j, expectation P (fun p => signedDrift P i j p * slope f j p)) =
      ∑ a ∈ words n r i, prob P a * expectation P (D a) := by
    simp only [expectation,signedDrift,D,sum_mul,mul_sum]
    rw [sum_comm]
    conv_lhs => arg 2; ext p; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun p _ => sum_congr rfl fun j _ => ?_
    ring
  rw [he,generator,size_bias hP i (fun p => f p (death (Lift.counts p m) i)),Lift.mean,
    sum_mul,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [← mul_sub,← mul_sub,← mul_add,abs_mul,abs_of_nonneg (Lift.nonneg P a)]
  apply mul_le_mul_of_nonneg_left _ (Lift.nonneg P a)
  simp only [expectation,← sum_sub_distrib,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  rw [← mul_sub,← mul_sub,← mul_add,abs_mul,abs_of_nonneg (P.nonneg p)]
  apply mul_le_mul_of_nonneg_left _ (P.nonneg p)
  let y := death (Lift.counts (force a p) m) i
  have h (a b c d : ℝ) : |a-c-d| ≤ |a-b| + |b-c-d| := by
    rw [show a-c-d = a-b+(b-c-d) by ring]
    exact abs_add_le _ _
  exact h _ (f p y) _ _

theorem centered_drift (P : Law (Pairing n r)) (i : Fin m)
    (f : Pairing n r → (Fin m → ℕ) → ℝ) (L : Fin m → ℝ)
    (hl : ∀ j p, |slope f j p| ≤ L j) :
    |(∑ j, expectation P (fun p => signedDrift P i j p * slope f j p)) -
      ∑ j, excess P i j * expectation P (slope f j)| ≤
      ∑ j, L j * expectation P (fun p => |signedDrift P i j p - excess P i j|) := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  simp only [expectation,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  rw [mul_left_comm (excess P i j),← mul_sub,← sub_mul,abs_mul,abs_mul,
    abs_of_nonneg (P.nonneg p)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hl j p)
    (abs_nonneg _)) (P.nonneg p)).trans_eq (by ring)

/-- The constant covariance term is kept signed. In particular there
is no indicator of unchanged marks multiplying the drift. -/
theorem generator_comparison (hP : Blocks P A) (i : Fin m)
    (f : Pairing n r → (Fin m → ℕ) → ℝ) (L : Fin m → ℝ)
    (hl : ∀ j p, |slope f j p| ≤ L j) {R : ℝ}
    (hr : (∑ a ∈ words n r i, prob P a * expectation P (remainder i a f)) ≤ R) :
    |generator P i f - ∑ j, excess P i j * expectation P (slope f j)| ≤
      ((∑ a ∈ words n r i, prob P a * expectation P (markCost i a f)) + R) +
      ∑ j, L j * expectation P (fun p => |signedDrift P i j p - excess P i j|) := by
  have h0 (x y z : ℝ) : |x-z| ≤ |x-y| + |y-z| := by
    rw [show x-z = x-y+(y-z) by ring]
    exact abs_add_le _ _
  exact (h0 _ _ _).trans (add_le_add ((generator_split hP i f).trans (add_le_add le_rfl hr))
    (centered_drift P i f L hl))

end Virial.RandomMatching.Connected
