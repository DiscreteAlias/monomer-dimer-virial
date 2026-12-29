import Virial.RandomNoiseTotals
import Virial.RandomNoiseCenter

/-! Stationary projection of a block turn matrix. Empty rows and columns
are kept as zeros so the same label space can be used after pooling. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open Matrix
variable {n r d : ℕ} (u : Stub n r → Fin d)

def active (i : Fin d) : ℝ := if pop u i = 0 then 0 else 1
def freq (i : Fin d) : ℝ := pop u i / ((n:ℝ)*r)
def proj : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => active u i * freq u j

theorem freq_total (hn : 0 < n) (hr : 3 ≤ r) : ∑ i, freq u i = 1 := by
  have hx : 0 < r := by omega
  rw [show ∑ i, freq u i = (∑ i, pop u i)/((n:ℝ)*r) by rw [sum_div]; rfl,
    total_pop,div_self (by positivity)]

theorem active_freq (i : Fin d) : active u i * freq u i = freq u i := by
  unfold active freq
  split
  · next h => simp [h]
  · ring

theorem stationary (hn : 0 < n) (hr : 3 ≤ r) : Projector (proj u) := by
  constructor
  · ext i j
    simp only [Matrix.mul_apply,proj,Matrix.of_apply]
    calc
      _ = ∑ k, (active u i * freq u j) * freq u k := by
        refine sum_congr rfl fun k _ => ?_
        calc
          _ = (active u i * freq u j) * (active u k * freq u k) := by ring
          _ = _ := by rw [active_freq]
      _ = _ := by rw [← mul_sum,freq_total u hn hr,mul_one]
  · simp only [Matrix.trace,Matrix.diag_apply,proj,Matrix.of_apply,active_freq,freq_total u hn hr]

theorem row_zero (hr : 3 ≤ r) {i : Fin d} (h : pop u i = 0) (j : Fin d) :
    incidence u i j = 0 := by
  have he := incidence_bounds u hr i j
  rw [h,mul_zero] at he
  exact le_antisymm he.2 he.1

theorem flow (hr : 3 ≤ r) (i j : Fin d) : pop u i * table u i j = incidence u i j := by
  rw [table_value]
  by_cases h : pop u i = 0
  · rw [h,zero_mul,row_zero u hr h j]
  field_simp

theorem active_table (hr : 3 ≤ r) (i j : Fin d) :
    table u i j * active u j = table u i j := by
  unfold active
  split
  · next h => rw [table_value,reflect,row_zero u hr h,zero_div,zero_mul]
  · ring

theorem regular (hr : 3 ≤ r) : Regular (extra r) (proj u) (table u) := by
  constructor
  · ext i j
    simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,proj,Matrix.of_apply,freq]
    calc
      _ = ∑ k, active u i * (incidence u j k / ((n:ℝ)*r)) := by
        refine sum_congr rfl fun k _ => ?_
        rw [reflect u j k,← flow u hr k j]
        ring
      _ = _ := by rw [← mul_sum,← sum_div,row_sum u hr]; ring
  · ext i j
    simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,proj,Matrix.of_apply,
      ← mul_assoc,active_table u hr,← sum_mul]
    simp_rw [table_value]
    rw [← sum_div,row_sum u hr]
    by_cases h : pop u i = 0
    · simp [active,h]
    · simp only [active,if_neg h]; field_simp

end Virial.RandomMatching.Inverse.Noise
