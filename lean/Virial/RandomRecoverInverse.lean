import Virial.RandomRecoverLimit

/-!
# Fixed inverse entries of the triangular recovery matrix

Rows of the inverse are computed by forward substitution. Continuity at
a matrix with nonzero diagonal follows one row at a time.
-/

noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching

def recoverInv (a : ℕ → ℕ → ℝ) (j i : ℕ) : ℝ :=
  ((if i = j then 1 else 0) - ∑ s ∈ range j,
    if _h : s < j then recoverInv a s i * a s j else 0) / a j j
termination_by j
decreasing_by omega

theorem recoverInv_eq (a : ℕ → ℕ → ℝ) (j i : ℕ) :
    recoverInv a j i =
      ((if i = j then 1 else 0) - ∑ s ∈ range j, recoverInv a s i * a s j) / a j j := by
  rw [recoverInv]
  have h : (∑ s ∈ range j, if s < j then recoverInv a s i * a s j else 0) =
      ∑ s ∈ range j, recoverInv a s i * a s j :=
    sum_congr rfl fun _ hs => if_pos (mem_range.mp hs)
  simp only [dite_eq_ite, h]

theorem recoverInv_apply (a : ℕ → ℕ → ℝ) (x y : ℕ → ℝ) (m : ℕ)
    (ha : ∀ j, j ≤ m → a j j ≠ 0)
    (hxy : ∀ j, j ≤ m → y j = ∑ s ∈ range (j+1), x s * a s j)
    (j : ℕ) (hj : j ≤ m) :
    (∑ i ∈ range (m+1), y i * recoverInv a j i) = x j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hh : (∑ i ∈ range (m+1), y i * (if i = j then 1 else 0)) = y j := by
      simp [mul_ite, hj]
    have he :
        (∑ i ∈ range (m+1), y i * ∑ s ∈ range j, recoverInv a s i * a s j) =
          ∑ s ∈ range j, x s * a s j := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun s hs => ?_
      have hsj := mem_range.mp hs
      rw [← ih s hsj (hsj.le.trans hj), sum_mul]
      exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    simp only [recoverInv_eq a j, ← mul_div_assoc, ← sum_div, mul_sub, sum_sub_distrib]
    rw [hh, he, hxy j hj, sum_range_succ, add_sub_cancel_left, mul_div_cancel_right₀ _ (ha j hj)]

theorem recoverInv_limit {a : ℕ → ℕ → ℕ → ℝ} {b : ℕ → ℕ → ℝ}
    (h : ∀ s k, Tendsto (fun n => a n s k) atTop (𝓝 (b s k)))
    (hb : ∀ k, b k k ≠ 0) (j i : ℕ) :
    Tendsto (fun n => recoverInv (a n) j i) atTop (𝓝 (recoverInv b j i)) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    simp only [recoverInv_eq _ j i]
    exact (tendsto_const_nhds.sub (tendsto_finset_sum _ fun s hs =>
      (ih s (mem_range.mp hs)).mul (h s j))).div (h j j) (hb j)

def recoverMatrix (r : ℕ) (g : PowerSeries ℝ) (s k : ℕ) : ℝ :=
  PowerSeries.coeff k (recoverP r ^ s * g)

variable {n r j : ℕ} {g : PowerSeries ℝ}

theorem recoverMatrix_ne (hr : 0 < r) (hg : PowerSeries.constantCoeff g = 1) (j : ℕ) :
    recoverMatrix r g j j ≠ 0 := by
  rw [recoverMatrix, recover_limit_diag hg]
  exact (pow_pos (Nat.cast_pos.mpr hr) j).ne'

theorem recover_inverse_limit (hr : 3 ≤ r) (h : RecoverLimit (fun n => recoverMean n r) g)
    (hg : PowerSeries.constantCoeff g = 1) (j i : ℕ) :
    Tendsto (fun n => recoverInv (recoverT n r) j i) atTop
      (𝓝 (recoverInv (recoverMatrix r g) j i)) := by
  exact recoverInv_limit (a := fun n => recoverT n r) (b := recoverMatrix r g)
    (fun s k => recoverColumn_limit hr h s k) (recoverMatrix_ne (by omega) hg) j i

theorem recover_coeff (hr : 0 < r) (hj : j ≤ n) (m : ℕ → ℝ) :
    coeff n (fun i => m i / pairingMean n r i) j =
    ∑ i ∈ range (j+1), PowerSeries.coeff i (recoverSeries n r m) * recoverInv (recoverT n r) j i :=
  (recoverInv_apply (recoverT n r) (coeff n (fun i => m i / pairingMean n r i))
    (fun i => PowerSeries.coeff i (recoverSeries n r m)) j
    (fun _ hs => (recoverT_pos hr (hs.trans hj)).ne')
    (fun _ hs => recover_triangular hr (hs.trans hj) m) j le_rfl).symm

end Virial.RandomMatching
