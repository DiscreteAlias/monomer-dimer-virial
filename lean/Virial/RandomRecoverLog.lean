import Virial.RandomRecoverPull
import Virial.RandomRecoverOutput
import Virial.RandomLogSeries

/-!
# The formal logarithm commutes with the inverse substitution
-/

noncomputable section
open Finset
open PowerSeries (C X constantCoeff)
namespace Virial.RandomMatching

variable {f g a : PowerSeries ℝ} {r : ℕ}

theorem recoverSub_log (ha : constantCoeff a = 0) (hf : constantCoeff f = 1) :
    PowerSeries.mk (logAt (recoverSub ha f)) = recoverSub ha (PowerSeries.mk (logAt f)) := by
  have hσ : constantCoeff (recoverSub ha X) = 0 := by rw [recoverSub_X, ha]
  have hu : constantCoeff (recoverSub ha f) = 1 := (recover_subst_const _ hσ f).trans hf
  apply PowerSeries.ext
  intro j
  have hp : logPart (recoverSub ha f) j = recoverSub ha (logPart f j) := by
    simp only [logPart, map_sum, map_mul, map_pow, map_sub, map_one, recover_map_C]
  rw [PowerSeries.coeff_mk, logAt_part hu (le_refl j), hp]
  have h₁ := recover_subst_coeff (recoverSub ha) hσ (logPart f j) 1 j
  have h₂ := recover_subst_coeff (recoverSub ha) hσ (PowerSeries.mk (logAt f)) 1 j
  rw [mul_one] at h₁ h₂
  rw [h₁, h₂]
  refine sum_congr rfl fun i hi => ?_
  rw [PowerSeries.coeff_mk, logAt_part hf (mem_range_succ_iff.mp hi)]

theorem recoverLog_div (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    PowerSeries.mk (logAt (f * g⁻¹)) =
      PowerSeries.mk (logAt f) - PowerSeries.mk (logAt g) := by
  have ht : constantCoeff (f * g⁻¹) = 1 := by simp [hf, hg, PowerSeries.constantCoeff_inv]
  have h := logAt_mul ht hg
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [hg]; norm_num), mul_one] at h
  exact eq_sub_of_add_eq h.symm

theorem recoverOutput_logAt (hr : 0 < r) (hf : constantCoeff f = 1)
    (hg : constantCoeff g = 1) (j : ℕ) :
    logAt (recoverOutput r g f) j = logPull r (fun k => logAt f k - logAt g k) j := by
  have ht : constantCoeff (f * g⁻¹) = 1 := by simp [hf, hg, PowerSeries.constantCoeff_inv]
  have h := congrArg (PowerSeries.coeff j) (recoverSub_log (recoverW_zero r) ht)
  have hz : constantCoeff (PowerSeries.mk (logAt f) - PowerSeries.mk (logAt g)) = 0 := by
    rw [map_sub, PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk]
    simp [logAt]
  rw [PowerSeries.coeff_mk, recoverLog_div hf hg, recover_logPull hr _ hz] at h
  simpa only [recoverOutput, map_sub, PowerSeries.coeff_mk] using h

end Virial.RandomMatching
