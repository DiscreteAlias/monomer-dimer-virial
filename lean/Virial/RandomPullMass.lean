import Virial.RandomColumnIdentity
import Virial.RandomDeconvolution

/-! The inverse substitution contracts finite absolute mass at the critical
weight. The infinite mean need not converge at the endpoint. -/

noncomputable section
open Finset
open PowerSeries (constantCoeff X)
namespace Virial.RandomMatching

variable {r : ℕ}

theorem pull_mass_one (hr : 3 ≤ r) (m : ℕ) :
    truncMass m (psVector (recoverW r)) ≤ 1 / ((r:ℝ)-1) := by
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hp : 0 < (r:ℝ) := by linarith
  have hq : 0 < (r:ℝ)-1 := by linarith
  have he : ∑ j ∈ range m, (1:ℝ) / (r:ℝ)^(j+1) =
      (1 - 1/(r:ℝ)^m)/((r:ℝ)-1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,ih,pow_succ]
      field_simp
      ring
  rw [truncMass,sum_range_succ']
  have hc (j : ℕ) : psVector (recoverW r) (j+1) = (1:ℝ) / (r:ℝ)^(j+1) := by
    simpa [psVector] using recoverW_coeff (by omega : 0 < r) j 0
  have hz : psVector (recoverW r) 0 = 0 := by
    rw [psVector,PowerSeries.coeff_zero_eq_constantCoeff_apply,recoverW_zero]
  have hpos (j : ℕ) : (0:ℝ) < 1 / (r:ℝ)^(j+1) := by positivity
  simp only [hz,abs_zero,add_zero,hc,abs_of_pos (hpos _)]
  rw [he]
  exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hq.le

theorem pull_mass_pow (hr : 3 ≤ r) (m l : ℕ) :
    truncMass m (psVector ((recoverW r)^l)) ≤ 1 / ((r:ℝ)-1)^l := by
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hq : 0 < (r:ℝ)-1 := by linarith
  induction l with
  | zero => simp [truncMass,psVector,PowerSeries.coeff_one,apply_ite abs]
  | succ l ih =>
    rw [pow_succ,psVector_mul,pow_succ]
    exact (truncMass_conv m _ _).trans ((mul_le_mul ih (pull_mass_one hr m)
      (truncMass_nonneg _ _) (by positivity)).trans_eq (by rw [div_mul_div_comm,one_mul]))

theorem pull_mass (hr : 3 ≤ r) (m : ℕ) (F : PowerSeries ℝ) :
    truncMass m (psVector (recoverSub (recoverW_zero r) F)) ≤
      ∑ j ∈ range (m+1), |PowerSeries.coeff j F| / ((r:ℝ)-1)^j := by
  let P := fun i j => PowerSeries.coeff i F * psVector ((recoverW r)^i) j
  have he (j : ℕ) (hj : j ≤ m) :
      psVector (recoverSub (recoverW_zero r) F) j = ∑ i ∈ range (m+1), P i j := by
    rw [psVector, composed_coeff]
    refine sum_subset (range_mono (Nat.succ_le_succ hj)) fun i _ hi => ?_
    simp only [P, psVector, recoverW, mul_pow, PowerSeries.coeff_X_pow_mul',
      if_neg (show ¬i ≤ j from fun h => hi (mem_range_succ_iff.mpr h)), mul_zero]
  calc
    _ = truncMass m (fun j => ∑ i ∈ range (m+1), P i j) :=
      sum_congr rfl fun j hj => congrArg _ (he j (mem_range_succ_iff.mp hj))
    _ ≤ _ := by
      refine (truncMass_sum _ m P).trans (sum_le_sum fun i _ => ?_)
      unfold P
      rw [truncMass_scale]
      exact (mul_le_mul_of_nonneg_left (pull_mass_pow hr m i)
        (abs_nonneg _)).trans_eq (by rw [← mul_div_assoc,mul_one])

theorem pull_inverse (hr : 3 ≤ r) :
    (composedMean r)⁻¹ = recoverSub (recoverW_zero r) ((PowerSeries.mk (occSeries r))⁻¹) := by
  have hd := composedMean_const hr
  have hu : constantCoeff (PowerSeries.mk (occSeries r)) = 1 := by
    rw [PowerSeries.constantCoeff_mk,occSeries_zero hr]
  have h : composedMean r * recoverSub (recoverW_zero r) ((PowerSeries.mk (occSeries r))⁻¹) = 1 := by
    rw [composedMean, ← map_mul, PowerSeries.mul_inv_cancel _ (by rw [hu]; norm_num),map_one]
  calc
    _ = (composedMean r)⁻¹ * 1 := (mul_one _).symm
    _ = _ := by
      rw [← h, ← mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [hd]; norm_num),one_mul]

end Virial.RandomMatching
