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

end Virial.RandomMatching
