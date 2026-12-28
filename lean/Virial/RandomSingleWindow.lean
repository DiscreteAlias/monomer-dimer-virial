import Virial.RandomSingleMass
import Virial.RandomSingleRecovery

/-! A vanishing price puts the public decoder in every fixed logarithmic window. -/
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse
open Estimation

variable {r : ℕ} {k : ℕ → ℕ} {l : Filter ℕ}

theorem depth_window (hr : 3 ≤ r) (hl : l ≤ atTop) (hg : Tendsto k l atTop)
    (hk : Tendsto (fun n => (k n:ℝ)/n) l (𝓝 0)) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in l, (2:ℝ) * depth n r (k n) ≤ c * Real.log n := by
  let S := Real.exp (2 / c)
  have hS : 1 ≤ S := Real.one_le_exp (by positivity)
  have hu := (depth_price hr hl hg hk hS).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  filter_upwards [hu,sublinear_range hr hl hk,tendsto_atTop.1 hg 1,
    (eventually_ge_atTop r).filter_mono hl] with n he hd ht hn
  let m := depth n r (k n)
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hn' : (r:ℝ) ≤ n := by exact_mod_cast hn
  have ht' : (1:ℝ) ≤ k n := by exact_mod_cast ht
  have hpos : 0 < (n:ℝ) := by linarith
  have hx : S^(2*m) ≤ (n:ℝ)^2 := by
    have h₁ : S^(2*m) * (S*(k n:ℝ)) < gap n r (k n) := by
      change S^(2*m) * (S * ((k n:ℝ)/gap n r (k n))) < 1 at he
      rw [← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ hd.2.1, one_mul] at he
      exact he
    have h₂ := le_mul_of_one_le_right (show 0 ≤ S^(2*m) by unfold S; positivity)
      (one_le_mul_of_one_le_of_one_le hS ht')
    refine (h₂.trans h₁.le).trans ?_
    unfold gap
    nlinarith [mul_le_mul_of_nonneg_right hn' hpos.le,
      mul_nonneg (show (0:ℝ) ≤ r-1 by linarith) (show (0:ℝ) ≤ k n by linarith)]
  have hu' := Real.log_le_log (show 0 < S^(2*m) by unfold S; positivity) hx
  rw [Real.log_pow, Real.log_pow, show Real.log S = 2/c from Real.log_exp _] at hu'
  push_cast at hu'
  rw [← mul_div_assoc, div_le_iff₀ hc] at hu'
  change (2:ℝ)*m ≤ _
  linarith

end Virial.RandomMatching.Inverse
