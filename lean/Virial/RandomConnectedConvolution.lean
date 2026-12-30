import Virial.RandomConnectedPorts

/-!
# Finite signed smoothing with three separate difference kernels
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

variable {G : Type} [AddCommGroup G]

variable [Fintype G] {V f : G → ℝ} {a b : ℝ}

def smooth (V f : G → ℝ) (x : G) := ∑ y, V y * f (x+y)

def delta (h : G) (f : G → ℝ) (x : G) := f (x+h) - f x

def diffKernel (h : G) (V : G → ℝ) (x : G) := V (x-h) - V x

theorem smooth_bound (ha : ∑ y, |V y| ≤ a) (hb : ∀ x, |f x| ≤ b) (x : G) :
    |smooth V f x| ≤ a*b := by
  have he := (abs_nonneg _).trans (hb x)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha he)
  rw [sum_mul]
  exact sum_le_sum fun y _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)

theorem smooth_move (h : G) (V f : G → ℝ) :
    delta h (smooth V f) = smooth V (delta h f) := by
  ext x
  simp only [delta,smooth,mul_sub,sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by rw [add_right_comm]

theorem smooth_diff (h : G) (V f : G → ℝ) :
    delta h (smooth V f) = smooth (diffKernel h V) f := by
  ext x
  simp only [smooth,diffKernel,delta,sub_mul,sum_sub_distrib]
  congr 1
  symm
  rw [← Equiv.sum_comp (Equiv.addRight h)]
  exact sum_congr rfl fun y _ => by simp only [Equiv.coe_addRight,add_sub_cancel_right]; rw [← add_assoc,add_right_comm]

theorem triple_identity (h k l : G) (V f : G → ℝ) :
    delta h (delta k (delta l (smooth V (smooth V (smooth V f))))) =
      smooth (diffKernel l V) (smooth (diffKernel k V) (smooth (diffKernel h V) f)) := by
  rw [smooth_diff l,smooth_move k,smooth_diff k,smooth_move h,smooth_move h,smooth_diff h]

theorem triple_diff (h k l : G) (D : G → ℝ)
    (hd : ∀ h, ∑ y, |diffKernel h V y| ≤ D h) (hb : ∀ x, |f x| ≤ b) (x : G) :
    |delta h (delta k (delta l (smooth V (smooth V (smooth V f))))) x| ≤
      D l * (D k * (D h * b)) := by
  rw [triple_identity]
  exact smooth_bound (hd l) (smooth_bound (hd k) (smooth_bound (hd h) hb)) x

end Window
end Virial.RandomMatching.Connected
