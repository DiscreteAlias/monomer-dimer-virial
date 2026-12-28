import Virial.RandomUniformColumns
import Virial.RandomReverseLog
import Virial.RandomMaximumTail

/-! Reverse the small-log comparison. Only the logarithm of the actual
matching array needs to be tight. This eliminates a moment assumption on
any externally coupled count vector. -/

noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching

variable {n r m : ℕ} {p : Pairing n r}

def sampleLog {n r : ℕ} (p : Pairing n r) : ℕ → ℝ := logError r (pairGraph p)

theorem sampleLog_zero (p : Pairing n r) : sampleLog p 0 = 0 := by
  simp [sampleLog,logError,residual,matchingCount_zero,pairingMean]

def prefixConstant (r : ℕ) (M : ℝ) : ℝ :=
  (2 * columnConstant r * Real.exp M + 2 * Real.exp (2*M)) * Real.exp M

theorem prefixConstant_pos (r : ℕ) (M : ℝ) : 0 < prefixConstant r M := by
  unfold prefixConstant columnConstant meanConstant
  positivity

theorem prefixConstant_small (r : ℕ) (M : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, prefixConstant r M * prefixRate n (logCut c n) ≤ 1/2 := by
  have ht : Tendsto (fun n => prefixConstant r M * prefixRate n (logCut c n)) atTop (𝓝 0) := by
    simpa only [prefixRate,mul_zero] using (logCut_pow_div hc 4).const_mul (prefixConstant r M)
  exact (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).mono fun _ hh => hh.le

theorem sampleExp_bound (hr : 3 ≤ r) (hm : m ≤ n) (hp : SimplePair p) :
    truncMass m (coeff n (pairRatio p)) ≤ Real.exp (truncMass m (coeff n (sampleLog p))) := by
  refine le_trans (le_of_eq ?_) (truncMass_exp hm (sampleLog p))
  exact truncMass_congr fun _ hj => (simple_exp_eq hr hp (hj.trans hm)).symm

theorem reverse_prefix_exp (hr : 3 ≤ r) (h : SmallCut n r m) (hp : SimplePair p)
    (hc : Clean p m) {c : ℕ → ℝ} (ha : ∀ k, k ≤ m → c k = circuitCount p k)
    {M : ℝ} (hM : truncMass m (coeff n (sampleLog p)) ≤ M) :
    truncMass m (fun j => seriesExp (cycleTarget r c) j - seriesExp (coeff n (sampleLog p)) j) ≤
      (2 * columnConstant r * Real.exp M + 2 * Real.exp (2*M)) * prefixRate n m := by
  have hm : m ≤ n := by have := h.half; omega
  have hε : 0 ≤ columnConstant r * prefixRate n m := by
    unfold columnConstant meanConstant prefixRate
    positivity
  let B := coeff n (pairRatio p)
  let A := cycleTarget r c
  let D := psVector (composedMean r)
  have hb : truncMass m B ≤ Real.exp M :=
    (sampleExp_bound hr hm hp).trans (Real.exp_le_exp.mpr hM)
  have h₁ : truncMass m (fun j => truncConv (seriesExp A) D j - truncConv B D j) ≤
      columnConstant r * prefixRate n m * Real.exp M := by
    have ht := column_transport B (uniform_column_error hr h)
    refine le_trans (le_of_eq ?_) (ht.trans (mul_le_mul_of_nonneg_left hb hε))
    refine truncMass_congr fun j hj => ?_
    exact congrArg (fun x => x - truncConv B D j) (clean_expansion hr hm hc ha j hj).symm
  have h₂ := (truncMass_inv_cancel m (seriesExp A) B (composedMean_const hr)
    (composed_inverse_bound hr m)).trans (mul_le_mul_of_nonneg_left h₁ (by norm_num))
  have h₃ : truncMass m (fun j => B j - seriesExp (coeff n (sampleLog p)) j) ≤
      2 * prefixRate n m * Real.exp (2*M) := by
    have ht := grid_exp_defect h.size hm (sampleLog p) (sampleLog_zero p)
    refine le_trans (le_of_eq ?_) (ht.trans ?_)
    · refine truncMass_congr fun j hj => ?_
      exact congrArg (fun x => x - seriesExp (coeff n (sampleLog p)) j)
        (simple_exp_eq hr hp (hj.trans hm)).symm
    · have hp₀ : 2 * (m:ℝ)^2 / n ≤ 2 * prefixRate n m := by
        have hm₀ : (1:ℝ) ≤ m := by exact_mod_cast h.start
        rw [mul_div_assoc,prefixRate]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (pow_le_pow_right₀ hm₀ (by decide : 2 ≤ 4)) (by positivity))
          (by norm_num)
      exact mul_le_mul hp₀ (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
        (by unfold prefixRate; positivity)
  exact ((truncMass_triangle m (seriesExp A) B _).trans (add_le_add h₂ h₃)).trans_eq (by ring)

/-- A pointwise inequality on the original simple graph. No count-distribution
hypothesis is used. The vector c can be the measured cycle counts themselves. -/
theorem matching_prefix_bound (hr : 3 ≤ r) (h : SmallCut n r m) (hp : SimplePair p)
    (hc : Clean p m) {c : ℕ → ℝ} (ha : ∀ k, k ≤ m → c k = circuitCount p k)
    {M : ℝ} (hM : truncMass m (coeff n (sampleLog p)) ≤ M)
    (hs : prefixConstant r M * prefixRate n m ≤ 1/2) :
    truncMass m (fun j => coeff n (sampleLog p) j - cycleTarget r c j) ≤
      2 * prefixConstant r M * prefixRate n m := by
  have hz : coeff n (sampleLog p) 0 = 0 := by simp [coeff,diff,sampleLog_zero]
  have h₁ := reverse_prefix_exp hr h hp hc ha hM
  have he : 0 ≤ (2 * columnConstant r * Real.exp M + 2 * Real.exp (2*M)) * prefixRate n m :=
    (truncMass_nonneg _ _).trans h₁
  have h₂ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hM) he
  rw [mul_right_comm _ (prefixRate n m) (Real.exp M)] at h₂
  have h₃ := reverse_log_stability (cycleTarget_zero r c) hz h₁ (h₂.trans hs)
  refine le_trans (le_of_eq ?_) (h₃.trans
    ((mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_))
  · unfold truncMass
    exact sum_congr rfl fun _ _ => abs_sub_comm _ _
  · unfold prefixConstant
    ring

end Virial.RandomMatching
