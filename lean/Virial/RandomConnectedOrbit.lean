import Mathlib.Analysis.SpecialFunctions.Exp
import Virial.RandomConnectedPorts

/-!
# Conditional characteristic function on a finite affine cube of fair switches
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

variable {G : Type} [AddCommGroup G]

def toss : List G → (G → ℂ) → G → ℂ
  | [], f, a => f a
  | x::xs, f, a => (toss xs f a + toss xs f (a+x))/2

def gap (z : ℂ) : ℝ := 1 - ‖(1+z)/2‖^2

def loss (χ : G → ℂ) : List G → ℝ
  | [] => 0
  | x :: xs => gap (χ x) + loss χ xs

theorem half_phase (z : ℂ) : ‖(1+z)/2‖ ≤ Real.exp (-gap z/2) := by
  let a := ‖(1+z)/2‖
  have he : (Real.exp (-gap z/2))^2 = Real.exp (-gap z) := by
    rw [sq,← Real.exp_add]
    congr 1
    ring
  have hs : a^2 ≤ (Real.exp (-gap z/2))^2 := by
    rw [he]
    have ht := Real.add_one_le_exp (-gap z)
    unfold a
    unfold gap at ht ⊢
    linarith
  change a ≤ _
  nlinarith [Real.exp_pos (-gap z/2)]

theorem toss_factor (χ : G → ℂ) (ha : ∀ x y, χ (x+y) = χ x * χ y)
    (xs : List G) (a b : G) : toss xs χ (a+b) = toss xs χ a * χ b := by
  induction xs generalizing a with
  | nil => exact ha _ _
  | cons x xs ih =>
    rw [toss,toss,ih,add_right_comm a b x,ih]
    ring

theorem fair_decay (χ : G → ℂ) (ha : ∀ x y, χ (x+y) = χ x * χ y)
    (hu : ∀ x, ‖χ x‖ = 1) (xs : List G) (a : G) :
    ‖toss xs χ a‖ ≤ Real.exp (-loss χ xs/2) := by
  induction xs with
  | nil => simp [toss,loss,hu]
  | cons x xs ih =>
    rw [toss,toss_factor χ ha,show (toss xs χ a + toss xs χ a * χ x)/2 =
      toss xs χ a * ((1+χ x)/2) from by ring,norm_mul]
    refine (mul_le_mul ih (half_phase _) (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add,loss]
    congr 1
    ring

end Window
end Virial.RandomMatching.Connected
