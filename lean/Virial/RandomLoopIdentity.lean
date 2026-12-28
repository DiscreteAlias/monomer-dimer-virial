import Virial.RandomLoopFactor

/-!
# The matching loop identity

Sum the product formula over both choices. The binomial moments of the
overlap count the labelled matchings, with a power of r for each free row.
-/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching

variable {n r : ℕ}

namespace Loop

private theorem binomial_padded {k : ℕ} (hk : k ≤ n) (y : PowerSeries ℝ) :
    (1+y)^k = ∑ i ∈ range (n+1), y^i * k.choose i := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one]
  refine sum_subset (range_mono (by omega)) ?_
  intro i _ hi
  rw [mem_range] at hi
  rw [Nat.choose_eq_zero_of_lt (by omega : k < i), Nat.cast_zero, mul_zero]

private theorem sum_overlap (p : Pairing n r) (i : ℕ) :
    (∑ f : Fin n → Fin r, ∑ g : Fin n → Fin r,
      ((stubOverlap p f g).card.choose i : PowerSeries ℝ)) =
    (stubCount p i : PowerSeries ℝ) * (r : PowerSeries ℝ)^(n-i) * (r : PowerSeries ℝ)^(n-i) := by
  have h := congrArg (fun a : ℕ => (a : PowerSeries ℝ)) (sum_choose_stubOverlap p i)
  simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using h

private theorem scale_term (p : Pairing n r) {i : ℕ} (hi : i ≤ n) :
    (PowerSeries.C ((r : ℝ)^2) * loopT r)^i *
      ((stubCount p i : PowerSeries ℝ) * (r : PowerSeries ℝ)^(n-i) * (r : PowerSeries ℝ)^(n-i)) =
    PowerSeries.C ((r : ℝ)^n * (r : ℝ)^n) *
      (PowerSeries.C (stubCount p i : ℝ) * loopT r ^ i) := by
  have he : (r : PowerSeries ℝ)^n = (r : PowerSeries ℝ)^i * (r : PowerSeries ℝ)^(n-i) := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  simp only [map_mul, map_pow, map_natCast, mul_pow]
  rw [he]
  ring

theorem sum_gain (p : Pairing n r) :
    (∑ f : Fin n → Fin r, ∑ g : Fin n → Fin r,
      (1 + PowerSeries.C ((r : ℝ)^2) * loopT r)^(stubOverlap p f g).card) =
    PowerSeries.C ((r : ℝ)^n * (r : ℝ)^n) *
      ∑ i ∈ range (n+1), PowerSeries.C (stubCount p i : ℝ) * loopT r ^ i := by
  let y := PowerSeries.C ((r : ℝ)^2) * loopT r
  have hk (f g : Fin n → Fin r) : (stubOverlap p f g).card ≤ n := by
    have hsub : stubOverlap p f g ⊆ stubGraph f := inter_subset_left
    exact (card_le_card hsub).trans_eq (card_stubGraph f)
  calc
    _ = ∑ f : Fin n → Fin r, ∑ g : Fin n → Fin r, ∑ i ∈ range (n+1),
          y^i * (stubOverlap p f g).card.choose i :=
      sum_congr rfl fun f _ => sum_congr rfl fun g _ => binomial_padded (hk f g) y
    _ = ∑ f : Fin n → Fin r, ∑ i ∈ range (n+1), ∑ g : Fin n → Fin r,
          y^i * (stubOverlap p f g).card.choose i :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i ∈ range (n+1), ∑ f : Fin n → Fin r, ∑ g : Fin n → Fin r,
          y^i * (stubOverlap p f g).card.choose i := sum_comm
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      simp only [← mul_sum, sum_overlap]
      exact scale_term p (mem_range_succ_iff.mp hi)
end Loop

/-- Exact loop expansion for every pairing, including repeated edges. -/
theorem loop_identity (hr : 3 ≤ r) (p : Pairing n r) :
    PowerSeries.mk (loopCoeff p) = loopA n r *
      ∑ i ∈ range (n+1), PowerSeries.C (stubCount p i : ℝ) * loopT r ^ i := by
  have hp : PowerSeries.C ((r : ℝ)^n * (r : ℝ)^n) ≠ 0 := by
    intro h
    have he := congrArg PowerSeries.constantCoeff h
    rw [PowerSeries.constantCoeff_C, map_zero] at he
    have hrp : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    exact (mul_pos (pow_pos hrp n) (pow_pos hrp n)).ne' he
  apply mul_left_cancel₀ hp
  rw [← Loop.sum_gram]
  simp only [Loop.gram_eq hr, ← mul_sum]
  rw [Loop.sum_gain]
  ring

end Virial.RandomMatching
