import Virial.RandomFlowProduct
import Virial.RandomFlowBox

/-!
# Absolute bounds for the product interpolation

When i and j are distinct, the two one-dimensional first differences
supply separate smoothing factors. When they coincide, use the single
second-difference estimate.
-/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Stein.Flow

variable {k : ℕ} {a : Fin k → ℝ} {u : ℝ}

theorem J_bound (ha : ∀ i, 0 ≤ a i) (hu : 0 ≤ u) (hv : u ≤ 1)
    (S : Finset (Counts (Fin k))) (i : Fin k) (x : Counts (Fin k)) :
    |J a S i x u| ≤ 2 := by
  refine box_one S (changed i (row a x u)) i ?_ ?_
  · intro s
    simp only [changed, if_pos rfl, row]
    exact D_sum (ha i) hu hv (x i) s
  · intro l hl s
    simp only [changed, if_neg hl, row]
    exact K_sum (ha l) hu hv (x l) s

private theorem mixed_same (ha : ∀ i, 0 ≤ a i) (hu : 0 < u) (hv : u ≤ 1)
    (S : Finset (Counts (Fin k))) (i : Fin k) (x : Counts (Fin k)) (hi : 0 < a i) :
    |∑ y ∈ S, ∏ l, changed i (changed i (row a x u)) l (y l)| ≤
      min 4 (2 / (u * (Real.sqrt (a i) * Real.sqrt (a i)))) := by
  rw [← sq, Real.sq_sqrt hi.le]
  refine box_one S (changed i (changed i (row a x u))) i ?_ ?_
  · intro s
    simp only [changed, if_pos rfl, row]
    exact le_min (DD_sum (ha i) hu.le hv (x i) s) (DD_smooth hi hu hv (x i) s)
  · intro l hl s
    simp only [changed, if_neg hl, row]
    exact K_sum (ha l) hu.le hv (x l) s

private theorem mixed_distinct (ha : ∀ i, 0 ≤ a i) (hu : 0 < u) (hv : u ≤ 1)
    (S : Finset (Counts (Fin k))) (i j : Fin k) (x : Counts (Fin k))
    (hi : 0 < a i) (hj : 0 < a j) (hij : i ≠ j) :
    |∑ y ∈ S, ∏ l, changed j (changed i (row a x u)) l (y l)| ≤
      min 4 (2 / (u * (Real.sqrt (a i) * Real.sqrt (a j)))) := by
  let F := changed j (changed i (row a x u))
  have hi' : F i = D (K (a i) u (x i)) := by
    simp only [F,changed,if_pos rfl,if_neg hij,row]
  have hj' : F j = D (K (a j) u (x j)) := by
    simp only [F,changed,if_pos rfl,if_neg hij.symm,row]
  have h (l : Fin k) (h₁ : l ≠ i) (h₂ : l ≠ j) (s : Finset ℕ) :
      ∑ z ∈ s, |F l z| ≤ 1 := by
    simp only [F, changed, if_neg h₁, if_neg h₂, row]
    exact K_sum (ha l) hu.le hv (x l) s
  refine le_min ?_ ?_
  · refine (box_two S F i j hij (A := 2) (B := 2) ?_ ?_ h).trans_eq (by norm_num)
    · intro s
      rw [hi']
      exact D_sum (ha i) hu.le hv (x i) s
    · intro s
      rw [hj']
      exact D_sum (ha j) hu.le hv (x j) s
  · have hi₀ (s : Finset ℕ) : ∑ z ∈ s, |F i z| ≤ 1 / Real.sqrt (u * a i) := by
      rw [hi']
      exact D_smooth hi hu hv (x i) s
    have hj₀ (s : Finset ℕ) : ∑ z ∈ s, |F j z| ≤ 1 / Real.sqrt (u * a j) := by
      rw [hj']
      exact D_smooth hj hu hv (x j) s
    refine (box_two S F i j hij hi₀ hj₀ h).trans ?_
    have he : Real.sqrt (u*a i) * Real.sqrt (u*a j) =
        u * (Real.sqrt (a i) * Real.sqrt (a j)) := by
      rw [Real.sqrt_mul hu.le, Real.sqrt_mul hu.le, mul_mul_mul_comm,
        ← sq, Real.sq_sqrt hu.le]
    rw [div_mul_div_comm,one_mul,he]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem J_diff (ha : ∀ i, 0 ≤ a i) (hu : 0 < u) (hv : u ≤ 1)
    (S : Finset (Counts (Fin k))) (i j : Fin k) (x : Counts (Fin k))
    (hi : 0 < a i) (hj : 0 < a j) :
    |J a S i (birth x j) u - J a S i x u| ≤
      (1-u) * min 4 (2 / (u * (Real.sqrt (a i) * Real.sqrt (a j)))) := by
  rw [J_birth, abs_mul, abs_of_nonneg (sub_nonneg.mpr hv)]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hv)
  by_cases h : i = j
  · subst j
    exact mixed_same ha hu hv S i x hi
  · exact mixed_distinct ha hu hv S i j x hi hj h

end Virial.RandomMatching.Stein.Flow
