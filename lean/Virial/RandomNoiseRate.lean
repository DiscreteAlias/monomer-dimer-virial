import Virial.RandomNoiseThreshold
import Virial.RandomNoiseTotals

/-! The leading trace term has the same interpolation at every positive even length, including the parallel-pair coordinate. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open Bass
variable {r : ℕ} {a : ℝ}

theorem target_rate (F : Base r) (hd : 3 ≤ r) (ha : 0 ≤ a) (hu : a ≤ 1) (i : ℕ) :
    ((2*(i+1):ℕ):ℝ) * (target F hd ha hu).rate i =
      (1-a^(2*(i+1))) * (extra r)^(2*(i+1)) +
      a^(2*(i+1))*(((2*(i+1):ℕ):ℝ)*(model hd F).rate i) := by
  simp only [target,withPairs,Base.profile,graph_rates,model_formula]
  by_cases hi : i = 0
  · subst i
    norm_num [pairRate,extra]
    <;> ring
  · simp only [if_neg hi,Spectrum.baseline,extra,pow_mul]
    push_cast
    have hx : 0 < (i:ℝ)+1 := by positivity
    field_simp
    <;> ring

theorem compare_rate {p q x y t u w b e f : ℝ}
    (hw : 1 ≤ w) (ha : 0 ≤ a) (hu : a ≤ 1)
    (hp : w*p = b+a*(w*q)) (hx : |x-w*t| ≤ e) (hy : |y-w*u| ≤ e)
    (hz : |x-(b+a*y)| ≤ f) :
    |p-t| ≤ |q-u|+(e+e+f) := by
  have h₁ : |a*(y-w*u)| ≤ e := by
    rw [abs_mul,abs_of_nonneg ha]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans hy
  have h₂ : |a*(w*(q-u))| ≤ w*|q-u| := by
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg (zero_le_one.trans hw)]
    exact mul_le_of_le_one_left (mul_nonneg (zero_le_one.trans hw) (abs_nonneg _)) hu
  have he := (abs_nonneg _).trans hx
  have hf := (abs_nonneg _).trans hz
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hw)
  rw [show w * |p-t| = |w * (p-t)| by rw [abs_mul,abs_of_nonneg (zero_le_one.trans hw)]]
  have hg := le_mul_of_one_le_left (show 0 ≤ e+e+f by positivity) hw
  rw [abs_le] at h₁ h₂ hx hz ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hx.1,hx.2,hz.1,hz.2,hg,hp]

end Virial.RandomMatching.Inverse.Noise
