import Virial.RandomSeriesExp
import Virial.RandomColumnBound

/-! Stability of a perturbed triangular map with invertible leading series. -/

noncomputable section
open Finset
namespace Virial.RandomMatching

def psVector (F : PowerSeries ℝ) (j : ℕ) : ℝ := PowerSeries.coeff j F

theorem psVector_mul (F G : PowerSeries ℝ) :
    psVector (F * G) = truncConv (psVector F) (psVector G) := by
  funext j
  rw [psVector,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

theorem truncMass_inv_cancel (m : ℕ) (A B : ℕ → ℝ) {D : PowerSeries ℝ}
    (h₀ : PowerSeries.constantCoeff D = 1)
    (hD : truncMass m (psVector D⁻¹) ≤ 2) :
    truncMass m (fun j => A j - B j) ≤
      2 * truncMass m (fun j => truncConv A (psVector D) j - truncConv B (psVector D) j) := by
  let F := PowerSeries.mk A - PowerSeries.mk B
  have he : psVector F = (fun j => A j - B j) := by
    funext j
    simp [psVector,F]
  have hd : psVector (F*D) =
      (fun j => truncConv A (psVector D) j - truncConv B (psVector D) j) := by
    rw [psVector_mul,he]
    funext j
    simp only [truncConv,sub_mul,sum_sub_distrib]
  have h := truncMass_conv m (psVector (F*D)) (psVector D⁻¹)
  rw [← psVector_mul, mul_assoc, PowerSeries.mul_inv_cancel _ (by rw [h₀]; norm_num),
    mul_one,he,hd] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hD (truncMass_nonneg _ _)).trans_eq (mul_comm _ _))

theorem seriesPow_bound (m : ℕ) (A : ℕ → ℝ) (l : ℕ) :
    truncMass m (seriesPow A l) ≤ truncMass m A ^ l := by
  induction l with
  | zero => simp [truncMass,seriesPow,PowerSeries.coeff_one,apply_ite abs]
  | succ l ih =>
    rw [seriesPow_succ,pow_succ]
    exact (truncMass_conv m _ _).trans (mul_le_mul_of_nonneg_right ih (truncMass_nonneg _ _))

theorem seriesExp_bound (m : ℕ) {A : ℕ → ℝ} (ha : A 0 = 0) :
    truncMass m (seriesExp A) ≤ Real.exp (truncMass m A) := by
  have hexp (x : ℝ) : HasSum (fun j : ℕ => x^j / (j.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  refine truncMass_series (U := fun l j => seriesPow A l j / (l.factorial:ℝ))
    (fun j _ => seriesExp_hasSum ha j) (hexp _) ?_
  intro l
  have hp : 0 < (l.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  simp only [div_eq_inv_mul,truncMass_scale,abs_of_pos (inv_pos.mpr hp)]
  exact mul_le_mul_of_nonneg_left (seriesPow_bound m A l) (inv_pos.mpr hp).le

variable {m : ℕ} {D : PowerSeries ℝ} {U : ℕ → ℕ → ℝ} {ε : ℝ}

/-- The triangular approximation controls its input as well as its error.
No probabilistic bound on the input sequence is needed. -/
theorem column_inversion (B A : ℕ → ℝ) (ha : A 0 = 0)
    (h₀ : PowerSeries.constantCoeff D = 1) (hD : truncMass m (psVector D⁻¹) ≤ 2)
    (hU : ∀ s, s ≤ m → truncMass (m-s) (fun j => U s j - psVector D j) ≤ ε)
    (he : ∀ j, j ≤ m → (∑ s ∈ range (j+1), B s * U s (j-s)) =
      truncConv (seriesExp A) (psVector D) j)
    (hε : ε ≤ 1/4) :
    truncMass m (fun j => B j - seriesExp A j) ≤ 4 * ε * Real.exp (truncMass m A) := by
  have hε₀ : 0 ≤ ε := (truncMass_nonneg _ _).trans (hU 0 (Nat.zero_le _))
  have hc := column_transport B hU
  have ht : truncMass m (fun j => truncConv B (psVector D) j -
      truncConv (seriesExp A) (psVector D) j) ≤ ε * truncMass m B := by
    refine le_trans (le_of_eq ?_) hc
    unfold truncMass
    refine sum_congr rfl fun j hj => ?_
    dsimp only
    rw [he j (mem_range_succ_iff.mp hj), abs_sub_comm]
  have h := (truncMass_inv_cancel m B (seriesExp A) h₀ hD).trans
    (mul_le_mul_of_nonneg_left ht (by norm_num))
  have hb : truncMass m B ≤ 2 * Real.exp (truncMass m A) := by
    have hh := truncMass_add m (fun j => B j - seriesExp A j) (seriesExp A)
    simp only [sub_add_cancel] at hh
    linarith only [h, hh, seriesExp_bound m ha, mul_le_mul_of_nonneg_right hε (truncMass_nonneg m B)]
  exact h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hε₀)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

end Virial.RandomMatching
