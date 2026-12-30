import Virial.RandomConnectedSpectrum

/-!
# Signed finite frequency plateaux and bounds for their first differences
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

variable {G : Type} [AddCommGroup G]

variable [Fintype G]

theorem amplitude_diff {a b : G → ℝ} {r : ℝ}
    (ha : ∑ x, (a x)^2 = 1) (hb : ∑ x, (b x)^2 = 1) (hr : 0 ≤ r)
    (hd : ∑ x, (a x-b x)^2 ≤ r^2) :
    ∑ x, |(a x)^2 - (b x)^2| ≤ 2*r := by
  have hs : ∑ x, (a x+b x)^2 ≤ 4 := by
    calc
      _ ≤ ∑ x, (2*(a x)^2+2*(b x)^2) :=
        sum_le_sum fun x _ => by nlinarith only [sq_nonneg (a x-b x)]
      _ = 4 := by rw [sum_add_distrib,← mul_sum,← mul_sum,ha,hb]; norm_num
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun x => |a x-b x|) (fun x => |a x+b x|)
  simp only [sq_abs,← abs_mul,show ∀ x, (a x-b x)*(a x+b x) = (a x)^2-(b x)^2 from
    fun x => by ring] at hc
  have hx := hc.trans (mul_le_mul hd hs (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  nlinarith only [hx,hr]

theorem amplitude_shift (h : G) {a : G → ℝ} {r : ℝ}
    (ha : ∑ x, (a x)^2 = 1) (hr : 0 ≤ r)
    (hd : ∑ x, (a (x-h)-a x)^2 ≤ r^2) :
    ∑ x, |diffKernel h (fun y => (a y)^2) x| ≤ 2*r := by
  have hb : ∑ x, (a (x-h))^2 = 1 := by
    simp_rw [sub_eq_add_neg]
    exact (Equiv.sum_comp (Equiv.addRight (-h)) (fun x => (a x)^2)).trans ha
  exact amplitude_diff hb ha hr hd

def plateau (R : ℝ) (W V : G → ℝ) (x : G) := (R*W x - V x)/(R-1)

theorem plateau_bound {R a b : ℝ} {W V : G → ℝ} (hr : 1 < R)
    (ha : ∑ x, |W x| ≤ a) (hb : ∑ x, |V x| ≤ b) :
    ∑ x, |plateau R W V x| ≤ (R*a+b)/(R-1) := by
  have hp : 0 < R-1 := by linarith
  simp only [plateau,abs_div,abs_of_pos hp,← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hp.le
  calc
    _ ≤ ∑ x, (R*|W x|+|V x|) := by
      refine sum_le_sum fun x _ => ?_
      simpa only [abs_mul,abs_of_pos (show 0 < R by linarith)] using abs_sub (R*W x) (V x)
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left ha (by linarith)) hb

theorem plateau_shift (h : G) {R a b : ℝ} {W V : G → ℝ} (hr : 1 < R)
    (ha : ∑ x, |diffKernel h W x| ≤ a) (hb : ∑ x, |diffKernel h V x| ≤ b) :
    ∑ x, |diffKernel h (plateau R W V) x| ≤ (R*a+b)/(R-1) := by
  have he : diffKernel h (plateau R W V) = plateau R (diffKernel h W) (diffKernel h V) := by
    ext x
    unfold diffKernel plateau
    ring
  rw [he]
  exact plateau_bound hr ha hb

end Window
end Virial.RandomMatching.Connected
