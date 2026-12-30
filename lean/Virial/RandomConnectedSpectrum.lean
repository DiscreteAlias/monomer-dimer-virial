import Virial.RandomConnectedOrbit
import Virial.RandomConnectedConvolution

/-!
# Finite Fourier smoothing of a test on each affine orbit
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

variable {G : Type} [AddCommGroup G]

variable {I : Type} [Fintype I]

theorem toss_sum (xs : List G) (χ : I → G → ℂ) (c : I → ℂ) (a : G) :
    toss xs (fun x => ∑ i, c i * χ i x) a = ∑ i, c i * toss xs (χ i) a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [toss,ih,ih,← sum_add_distrib,Finset.sum_div]
    exact sum_congr rfl fun i _ => by rw [toss]; ring

theorem toss_sub (xs : List G) (f g : G → ℂ) (a : G) :
    toss xs (fun x => f x - g x) a = toss xs f a - toss xs g a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [toss,ih,ih,toss,toss]
    ring

theorem lost_modes (χ : I → G → ℂ) (ha : ∀ i x y, χ i (x+y) = χ i x * χ i y)
    (hu : ∀ i x, ‖χ i x‖ = 1) (xs : List G) (a : G)
    (f g : G → ℂ) (c : I → ℂ) (he : ∀ x, f x - g x = ∑ i, c i * χ i x)
    {B : ℝ} (hd : ∀ i, c i = 0 ∨ B ≤ loss (χ i) xs) :
    ‖toss xs f a - toss xs g a‖ ≤ (∑ i, ‖c i‖)*Real.exp (-B/2) := by
  rw [← toss_sub,funext he,toss_sum,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rcases hd i with h|h
  · simp [h]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((fair_decay _ (ha i) (hu i) xs a).trans
    (Real.exp_le_exp.mpr (by linarith))) (norm_nonneg _)

variable [Fintype G]

def gain (V : G → ℝ) (χ : G → ℂ) := ∑ y, (V y:ℂ)*χ y

theorem fourier_step (V f : G → ℝ) (χ : I → G → ℂ)
    (ha : ∀ i x y, χ i (x+y) = χ i x * χ i y)
    (c : I → ℂ) (he : ∀ x, (f x:ℂ) = ∑ i, c i * χ i x) (x : G) :
    (smooth V f x:ℂ) = ∑ i, (c i * gain V (χ i))*χ i x := by
  simp only [smooth,Complex.ofReal_sum,Complex.ofReal_mul,he,ha,gain,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun y _ => by ring

theorem smooth_orbit (V f : G → ℝ) (χ : I → G → ℂ)
    (ha : ∀ i x y, χ i (x+y) = χ i x * χ i y)
    (hu : ∀ i x, ‖χ i x‖ = 1) (xs : List G) (a : G)
    (c : I → ℂ) (he : ∀ x, (f x:ℂ) = ∑ i, c i * χ i x)
    {B : ℝ} (hd : ∀ i, gain V (χ i) = 1 ∨ B ≤ loss (χ i) xs) :
    ‖toss xs (fun x => (f x:ℂ)) a -
      toss xs (fun x => (smooth V (smooth V (smooth V f)) x:ℂ)) a‖ ≤
      (∑ i, ‖c i*(1-gain V (χ i)^3)‖)*Real.exp (-B/2) := by
  have h1 := fourier_step V f χ ha c he
  have h2 := fourier_step V _ χ ha _ h1
  have h3 := fourier_step V _ χ ha _ h2
  refine lost_modes χ ha hu xs a _ _ (fun i => c i*(1-gain V (χ i)^3)) ?_ ?_
  · intro x
    rw [he,h3,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  intro i
  exact (hd i).imp_left fun hi => by simp [hi]

end Window
end Virial.RandomMatching.Connected
