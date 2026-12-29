import Virial.RandomNoiseIdeal
import Virial.RandomNoisePerturb

/-! Uniform bounds and row sums for the exact and ideal transition matrices. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {n r d : ℕ} (u : Stub n r → Fin d) {a : ℝ}

theorem extra_bounds (hr : 3 ≤ r) : 0 ≤ extra r ∧ extra r ≤ r := by
  have h : (3:ℝ) ≤ r := by exact_mod_cast hr
  unfold extra
  constructor <;> linarith

theorem table_rows (hr : 3 ≤ r) (i : Fin d) :
    ∑ j, table u i j = extra r * active u i := by
  simp_rw [table_value]
  rw [← sum_div,row_sum u hr]
  unfold active
  split
  · next h => simp [h]
  · next h => field_simp

theorem table_norm (hr : 3 ≤ r) (i j : Fin d) : |table u i j| ≤ r := by
  have hb := incidence_bounds u hr i j
  have hp : 0 ≤ pop u i := Nat.cast_nonneg _
  rw [table_value,abs_of_nonneg (div_nonneg hb.1 hp)]
  rcases hp.eq_or_lt with h|h
  · rw [← h,div_zero]; exact Nat.cast_nonneg _
  · rw [div_le_iff₀ h]
    exact hb.2.trans (mul_le_mul_of_nonneg_right (extra_bounds hr).2 hp)

theorem freq_norm (hn : 0 < n) (hr : 3 ≤ r) (i : Fin d) : |freq u i| ≤ 1 := by
  have h (j : Fin d) (_ : j ∈ univ) : 0 ≤ freq u j :=
    div_nonneg (Nat.cast_nonneg _) (by positivity)
  rw [abs_of_nonneg (h _ (mem_univ _))]
  exact (single_le_sum h (mem_univ _)).trans_eq (freq_total u hn hr)

theorem ideal_norm (hn : 0 < n) (hr : 3 ≤ r) (ha : 0 ≤ a) (hu : a ≤ 1)
    (i j : Fin (d+1)) : |ideal u a i j| ≤ r := by
  obtain ⟨e,f,g,h⟩ := ideal_value hr u a
  have hx : |extra r| ≤ (r:ℝ) := by rw [abs_of_nonneg (extra_bounds hr).1]; exact (extra_bounds hr).2
  have hy : |1-a| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hu)]; linarith
  have hw (i : Fin d) : |active u i| ≤ 1 := by unfold active; split <;> simp
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [e,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hx
    · rw [f,abs_mul,abs_mul,abs_of_nonneg ha]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        ((mul_le_of_le_one_right ha (freq_norm u hn hr j)).trans hu)).trans hx
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [g,abs_mul,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        ((mul_le_of_le_one_right (abs_nonneg _) hy).trans (hw i))).trans hx
    · rw [h,abs_mul,abs_of_nonneg ha]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (table_norm u hr i j)

theorem ideal_rows (hn : 0 < n) (hr : 3 ≤ r) (a : ℝ) (i : Fin (d+1)) :
    ∑ j, ideal u a i j = extra r * (if i = 0 then 1 else active (withDummy u) i) := by
  obtain ⟨e,f,g,h⟩ := ideal_value hr u a
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [Fin.sum_univ_succ,e]
    simp only [f,← mul_sum,freq_total u hn hr,if_true]
    ring
  · rw [Fin.sum_univ_succ,g]
    simp only [h,← mul_sum,table_rows u hr,Fin.succ_ne_zero,if_false,active,pop_succ]
    ring

end Virial.RandomMatching.Inverse.Noise
