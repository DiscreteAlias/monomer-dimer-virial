import Virial.RandomCore

/-! Finite absolute coefficient sums, with constants independent of the cutoff. -/

noncomputable section
open Finset
namespace Virial.RandomMatching

def truncMass (m : ℕ) (A : ℕ → ℝ) : ℝ := ∑ j ∈ range (m+1), |A j|

def truncConv (A B : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ a ∈ range (j+1), A a * B (j-a)

theorem truncMass_nonneg (m : ℕ) (A : ℕ → ℝ) : 0 ≤ truncMass m A :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem truncMass_mono {m l : ℕ} (h : m ≤ l) (A : ℕ → ℝ) :
    truncMass m A ≤ truncMass l A :=
  sum_le_sum_of_subset_of_nonneg (range_mono (by omega : m+1 ≤ l+1))
    (fun _ _ _ => abs_nonneg _)

theorem truncMass_scale (m : ℕ) (a : ℝ) (A : ℕ → ℝ) :
    truncMass m (fun j => a * A j) = |a| * truncMass m A := by
  simp only [truncMass, abs_mul, mul_sum]

theorem truncMass_add (m : ℕ) (A B : ℕ → ℝ) :
    truncMass m (fun j => A j + B j) ≤ truncMass m A + truncMass m B := by
  rw [truncMass, truncMass, truncMass, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_add_le _ _

theorem truncMass_triangle (m : ℕ) (A B C : ℕ → ℝ) :
    truncMass m (fun j => A j - C j) ≤
      truncMass m (fun j => A j - B j) + truncMass m (fun j => B j - C j) := by
  simpa only [sub_add_sub_cancel] using
    truncMass_add m (fun j => A j - B j) (fun j => B j - C j)

theorem abs_le_truncMass {m j : ℕ} (hj : j ≤ m) (A : ℕ → ℝ) :
    |A j| ≤ truncMass m A :=
  single_le_sum (f := fun j => |A j|) (fun _ _ => abs_nonneg _) (mem_range_succ_iff.mpr hj)

theorem truncMass_sum {ι : Type*} (s : Finset ι) (m : ℕ) (A : ι → ℕ → ℝ) :
    truncMass m (fun j => ∑ i ∈ s, A i j) ≤ ∑ i ∈ s, truncMass m (A i) := by
  unfold truncMass
  rw [sum_comm (s := s)]
  exact sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _

theorem truncMass_conv (m : ℕ) (A B : ℕ → ℝ) :
    truncMass m (truncConv A B) ≤ truncMass m A * truncMass m B := by
  let T := fun j a : ℕ => if a ≤ j then A a * B (j-a) else 0
  have h (j : ℕ) (hj : j ≤ m) : truncConv A B j = ∑ a ∈ range (m+1), T j a := by
    calc
      _ = ∑ a ∈ range (j+1), T j a := sum_congr rfl fun a ha =>
        (if_pos (mem_range_succ_iff.mp ha)).symm
      _ = _ := sum_subset (range_mono (by omega : j+1 ≤ m+1)) fun a _ ha =>
        if_neg (fun hx => ha (mem_range_succ_iff.mpr hx))
  calc
    _ ≤ ∑ j ∈ range (m+1), ∑ a ∈ range (m+1), |T j a| := by
      apply sum_le_sum
      intro j hj
      rw [h j (mem_range_succ_iff.mp hj)]
      exact abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [sum_comm, truncMass m A, sum_mul]
      refine sum_le_sum fun a ha => ?_
      have ham := mem_range_succ_iff.mp ha
      have hz : ∑ j ∈ range a, |T j a| = 0 := by
        refine sum_eq_zero fun j hj => ?_
        simp [T, not_le.mpr (mem_range.mp hj)]
      calc
        _ = (∑ j ∈ range a, |T j a|) + ∑ j ∈ range (m-a+1), |T (a+j) a| := by
          rw [← sum_range_add, show a+(m-a+1) = m+1 by omega]
        _ = |A a| * truncMass (m-a) B := by
          rw [hz, zero_add, truncMass, mul_sum]
          simp [T, abs_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left (truncMass_mono (Nat.sub_le _ _) B) (abs_nonneg _)

end Virial.RandomMatching
