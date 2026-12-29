import Virial.RandomBicyclePairs
import Virial.RandomBicycleOverlap
import Virial.RandomLiftForce

/-!
# Finite second-moment reduction for the signed statistic in degree nine

The critical term uses signed sums before taking absolute values.
The count estimates for the diagonal and for excess at least three,
and the comparison of the raw law to the leading pattern weights, are
separate inputs. This file does not postulate a variance bound.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle
open Inverse.Estimation Inverse.Lift

variable {n : ℕ} {ι : Type*} {r B A : ℝ} {e : ℕ}

def variance (P : Law (Pairing n 9)) (t : ℕ) :=
  expectation P fun p => (statistic t p - expectation P (statistic t))^2

theorem shifted (P : Law (Pairing n 9)) (t : ℕ) (m : ℝ) :
    expectation P (fun p => (statistic t p - m)^2) =
    expectation P (fun p => statistic t p ^ 2) -
      2*m * expectation P (statistic t) + m^2 := by
  have hc : m^2 = ∑ p, P.mass p * m^2 := by rw [← sum_mul,total,one_mul]
  unfold expectation
  conv_rhs => rw [hc,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun p _ => by ring

theorem compare_center (P : Law (Pairing n 9)) (t : ℕ) (m : ℝ) :
    variance P t ≤ expectation P (fun p => (statistic t p - m)^2) := by
  rw [variance,shifted,shifted]
  nlinarith only [sq_nonneg (expectation P (statistic t) - m)]

def count (t : ℕ) (p : Pairing n 9) : ℝ :=
  (family p t).card + ((selected t p (high p)).card : ℝ)

theorem raw_moment (P : Law (Pairing n 9)) (t : ℕ) :
    expectation P (fun p => statistic t p ^ 2) ≤
      expectation P (count t) * polyWeight t ^ 2 +
      expectation P (fun p => cross t p (apart p)) +
      expectation P (fun p => cross t p (critical p)) := by
  unfold expectation
  rw [sum_mul,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [mul_assoc,← mul_add,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (P.nonneg _)
  dsimp only
  rw [square,count,add_mul]
  have hx := (le_abs_self _).trans (absolute_cross p t (high p))
  linarith only [diagonal_bound p t,hx]

/-- The signed sum for a given number of marked edges is a sum of
products of two completions, with a single shared weight. -/
structure Grouping (ι : Type*) (r B : ℝ) where
  sizes : Finset ℕ
  marks : ℕ → Finset ι
  w : ℕ → ι → ℝ
  first : ℕ → ι → Completion r B
  second : ℕ → ι → Completion r B

def Grouping.leading (G : Grouping ι r B) (t : ℕ) (N : ℝ) :=
  (∑ h ∈ G.sizes, overlapSum t h (G.marks h) (G.w h) (G.first h) (G.second h)) / N^2

def Grouping.cost (G : Grouping ι r B) (A : ℝ) (e : ℕ) :=
  ∀ h ∈ G.sizes, ∑ i ∈ G.marks h, |G.w h i| ≤ A * (h:ℝ)^e * 8^h

def overlapConstant (A B : ℝ) (e : ℕ) : ℝ :=
  A * (8 * 65^3 * B^2)^2 * geometry e

/-- Finite form with the ideal one-copy mean m. The three error allowances
represent the finite-size corrections for the indicated pattern sums.
All three may have either sign before taking absolute values. -/
theorem variance_reduction (P : Law (Pairing n 9)) (t : ℕ) (N m : ℝ)
    (G : Grouping ι r B) (hr : 6 ≤ r) (hb : 1 ≤ B) (ha : 0 ≤ A)
    (hc : G.cost A e) {ε₁ ε₂ ε₃ : ℝ}
    (hm : |expectation P (statistic t) - m| ≤ ε₁)
    (hd : |expectation P (fun p => cross t p (apart p)) - m^2| ≤ ε₂)
    (ho : |expectation P (fun p => cross t p (critical p)) - G.leading t N| ≤ ε₃) :
    variance P t ≤ expectation P (count t) * polyWeight t ^ 2 +
      (2*|m| *ε₁ + ε₂ + ε₃) +
      overlapConstant A B e * ((t+1:ℝ)*r^t/N)^2 := by
  have hx : |G.leading t N| ≤ overlapConstant A B e * ((t+1:ℝ)*r^t/N)^2 :=
    overlap_bound hr hb ha N t G.sizes G.marks G.w G.first G.second hc
  have hy : -(m*(expectation P (statistic t)-m)) ≤ |m| *ε₁ := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
  refine (compare_center P t m).trans ?_
  rw [shifted]
  linarith only [raw_moment P t,hy,(abs_le.mp hd).2,(abs_le.mp ho).2,(abs_le.mp hx).2]

/-- The finite-size error may be estimated one pattern at a time, even
though the leading term must be grouped before taking absolute values. -/
theorem relative_error (S : Finset ι) (f g : ι → ℝ) {δ M : ℝ} (hd : 0 ≤ δ)
    (he : ∀ i ∈ S, |f i - g i| ≤ δ * |g i|) (hm : ∑ i ∈ S, |g i| ≤ M) :
    |(∑ i ∈ S, f i) - ∑ i ∈ S, g i| ≤ δ*M := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum he).trans
    (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hm hd))

end Virial.RandomMatching.Bicycle
