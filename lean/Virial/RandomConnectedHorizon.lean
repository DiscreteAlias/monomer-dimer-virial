import Virial.RandomConnectedExponent

/-!
# Room for empirical perturbations at the critical horizon
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

def ampl (l : ℕ) : ℝ := 4000000*(1+l*(67*42:ℝ))
def cutoff (n l : ℕ) := (n:ℝ)*decay^l / ampl l
def risk (l : ℕ) : ℝ := 2*(66+66*66)*41*(ampl l)^2/(25/18)^l

theorem ampl_bound (l : ℕ) : 200 ≤ ampl l := by
  unfold ampl
  linarith [Nat.cast_nonneg (α := ℝ) l]

theorem decay_pos : 0 < decay := by
  unfold decay retention
  linarith [beta_spec.2.2.1]

theorem reserve {n l : ℕ} (hc : growth^l ≤ n) :
    ((25:ℝ)/18)^l ≤ n * (decay^l)^2 := by
  have hg := growth_bounds.2.2.1
  have he : 25/18 ≤ growth * decay^2 := by
    have ht : growth * decay^2 = growth^2 / 2 := by unfold growth; ring
    rw [ht]
    nlinarith
  refine (pow_le_pow_left₀ (by norm_num) he l).trans ?_
  rw [mul_pow,← pow_mul,mul_comm 2 l,pow_mul]
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

theorem cut_bounds {n l : ℕ} (hc : growth^l ≤ n) (ha : ampl l ≤ (25/18)^l) :
    1 ≤ cutoff n l ∧ 200 * cutoff n l ≤ n := by
  have h0 := decay_pos
  have h1 : decay^l ≤ 1 := pow_le_one₀ h0.le growth_bounds.2.1
  have h2 : 0 < ampl l := lt_of_lt_of_le (by norm_num) (ampl_bound _)
  have h3 : (n:ℝ) * decay^l ≤ n := mul_le_of_le_one_right (by positivity) h1
  constructor
  · rw [cutoff,le_div_iff₀ h2,one_mul]
    exact ha.trans ((reserve hc).trans (mul_le_mul_of_nonneg_left
      (by nlinarith [show 0 ≤ decay^l by positivity]) (by positivity)))
  · rw [cutoff,← mul_div_assoc,div_le_iff₀ h2]
    linarith only [mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 200),
      mul_le_mul_of_nonneg_left (ampl_bound l) (Nat.cast_nonneg (α := ℝ) n)]

end Window
end Virial.RandomMatching.Connected
