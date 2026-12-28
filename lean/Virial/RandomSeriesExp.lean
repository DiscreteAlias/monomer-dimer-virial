import Virial.RandomTruncation

/-! Coefficientwise exponential and finite absolute sums. -/

noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching

def seriesPow (A : ℕ → ℝ) (l j : ℕ) : ℝ :=
  PowerSeries.coeff j ((PowerSeries.mk A)^l)

def seriesExp (A : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ l ∈ range (j+1), seriesPow A l j / (l.factorial : ℝ)

theorem seriesPow_succ (A : ℕ → ℝ) (l : ℕ) :
    seriesPow A (l+1) = truncConv (seriesPow A l) A := by
  funext j
  rw [seriesPow, pow_succ, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [truncConv, seriesPow, PowerSeries.coeff_mk]

theorem seriesPow_one (A : ℕ → ℝ) : seriesPow A 1 = A := by
  funext j
  simp [seriesPow]

theorem seriesExp_hasSum {A : ℕ → ℝ} (ha : A 0 = 0) (j : ℕ) :
    HasSum (fun l : ℕ => seriesPow A l j / (l.factorial : ℝ)) (seriesExp A j) := by
  refine hasSum_sum_of_ne_finset_zero (s := range (j+1)) ?_
  intro l hl
  obtain ⟨D,hD⟩ := PowerSeries.X_dvd_iff.mpr
    (by rw [PowerSeries.constantCoeff_mk,ha] : PowerSeries.constantCoeff (PowerSeries.mk A) = 0)
  rw [seriesPow, hD, mul_pow, PowerSeries.coeff_X_pow_mul',
    if_neg (by rw [mem_range] at hl; omega), zero_div]

theorem truncMass_conv_sub (m : ℕ) (A B D : ℕ → ℝ) :
    truncMass m (fun j => truncConv A D j - truncConv B D j) ≤
      truncMass m (fun j => A j - B j) * truncMass m D := by
  have he : (fun j => truncConv A D j - truncConv B D j) =
      truncConv (fun j => A j - B j) D := by
    funext j
    simp only [truncConv, sub_mul, sum_sub_distrib]
  rw [he]
  exact truncMass_conv _ _ _

variable {m : ℕ}

theorem truncMass_series {U : ℕ → ℕ → ℝ} {V : ℕ → ℝ} {v : ℕ → ℝ} {a : ℝ}
    (hu : ∀ j : ℕ, j ≤ m → HasSum (fun l => U l j) (V j))
    (hv : HasSum v a) (hh : ∀ l, truncMass m (U l) ≤ v l) : truncMass m V ≤ a := by
  have ht : Tendsto (fun L => truncMass m (fun j => ∑ l ∈ range L, U l j))
      atTop (𝓝 (truncMass m V)) :=
    tendsto_finset_sum _ fun j hj => (hu j (mem_range_succ_iff.mp hj)).tendsto_sum_nat.abs
  exact le_of_tendsto_of_tendsto' ht hv.tendsto_sum_nat fun L =>
    (truncMass_sum (range L) m U).trans (sum_le_sum fun l _ => hh l)

end Virial.RandomMatching
