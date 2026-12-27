import Virial.RandomRecoverInverse
import Virial.RandomRecoverSubst
import Virial.RandomRecoverPair

/-!
# Identification of the inverse at fixed order

At finite n the exact inverse acts on the loop coefficients. In the
limit the inverse divides by the limiting mean and substitutes X/(r-X).
-/

noncomputable section
open Finset
open PowerSeries (C X constantCoeff)
namespace Virial.RandomMatching

variable {n r j : ℕ} {g : PowerSeries ℝ}

def recoverOutput (r : ℕ) (g y : PowerSeries ℝ) : PowerSeries ℝ :=
  recoverSub (recoverW_zero r) (y * g⁻¹)

theorem recoverOutput_eq (hr : 0 < r) (hg : constantCoeff g = 1) (y : PowerSeries ℝ) :
    recoverSub (recoverP_zero r) (recoverOutput r g y) * g = y := by
  rw [recoverOutput, recoverPW_apply hr, mul_assoc,
    PowerSeries.inv_mul_cancel _ (by rw [hg]; norm_num), mul_one]

theorem recoverOutput_coeff (hr : 0 < r) (hg : constantCoeff g = 1)
    (y : PowerSeries ℝ) (j : ℕ) :
    PowerSeries.coeff j (recoverOutput r g y) =
      ∑ i ∈ range (j+1), PowerSeries.coeff i y * recoverInv (recoverMatrix r g) j i := by
  symm
  refine recoverInv_apply (recoverMatrix r g)
    (fun s => PowerSeries.coeff s (recoverOutput r g y)) (fun i => PowerSeries.coeff i y)
    j (fun k _ => recoverMatrix_ne hr hg k) ?_ j le_rfl
  intro k _
  have h := recover_subst_coeff (recoverSub (recoverP_zero r))
    (by rw [recoverSub_X]; exact recoverP_zero r) (recoverOutput r g y) g k
  rw [recoverOutput_eq hr hg] at h
  simp only [recoverSub_X] at h
  exact h

theorem recover_pair_coeff (hr : 3 ≤ r) (hj : j ≤ n) (p : Pairing n r) :
    coeff n (pairRatio p) j =
      ∑ i ∈ range (j+1), loopCoeff p i * recoverInv (recoverT n r) j i := by
  symm
  exact recoverInv_apply (recoverT n r) (coeff n (pairRatio p)) (loopCoeff p) j
    (fun _ hk => (recoverT_pos (by omega : 0 < r) (hk.trans hj)).ne')
    (fun _ hk => loopCoeff_triangular hr p (hk.trans hj)) j le_rfl

end Virial.RandomMatching
