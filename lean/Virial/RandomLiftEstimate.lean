import Virial.RandomLiftBudget
import Virial.RandomLiftVariance

/-! Explicit approximation by independent Poisson variables. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift
open Estimation

variable {n r m : ℕ} {A U : ℝ} {P : Law (Pairing n r)}

theorem cost_le (b : Budget n r m A U) (hA : 0 ≤ A) (hP : Blocks P A) (μ : Means) :
    cost P μ m A ≤ 2 * drift P μ m + 28 * U^7 / n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast b.hn
  have hu := b.pos
  have h₁ := b.first_le hA hP
  have h₂ := second_bound hP b.hn hA b.order_le (b.type_order hA le_rfl) (b.factor_small hA)
  have h₃ := b.size_le m (by omega)
  have h₄ := first_nonneg P m
  have h₅ := pow_le_pow_right₀ b.one (by decide : 5 ≤ 7)
  have h₆ : (factor n (2*m) A * n) * first P m ^ 2 ≤ U^3 * (U^2)^2 :=
    mul_le_mul (b.factor_le hA) (pow_le_pow_left₀ h₄ h₁ _) (by positivity) (by positivity)
  have h₇ : (jointCost n r (4*m) A * n) * m^2 ≤ U^3 * U^2 :=
    mul_le_mul (b.joint_le hA) (pow_le_pow_left₀ (Nat.cast_nonneg _) h₃ _) (by positivity) (by positivity)
  have h₈ : (penalty n r m A * n) * first P m ≤ (4 * U ^ 3) * U^2 :=
    mul_le_mul (b.penalty_le hA) h₁ h₄ (by positivity)
  unfold cost
  apply add_le_add le_rfl
  rw [le_div_iff₀ hn]
  linarith [mul_le_mul_of_nonneg_right h₂ hn.le]

theorem clean_le (b : Budget n r m A U) (hA : 0 ≤ A) (hP : Blocks P A) (hs : simple P) :
    eventMass P {p | ¬ CleanSimple p m} ≤ 28 * U^7 / n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast b.hn
  have hu := b.pos
  have hh := b.order_le
  have hk : 2*m ≤ 4*m := by omega
  have hb := hP.symmetry.image_bound b.hn hA (b.type_order hA hk)
  have he := clean_bound b.hn hA hb (hk.trans hh) hs
  rw [show 2*m/2 = m by omega] at he
  refine he.trans ?_
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hn.le
  have hg := one_base r hA
  refine le_trans (mul_le_mul (b.size_le _ hk) ((pow_le_pow_right₀ hg hk).trans b.grow)
    (by positivity) hu.le) ?_
  rw [← sq]
  linarith [pow_le_pow_right₀ b.one (by decide : 2 ≤ 7),show 0 ≤ U^7 by positivity]


def exactRates (P : Law (Pairing n r)) : Means where
  rate i := expectation P (fun p => circuitCount p (2*(i+1)))
  nonneg i := sum_nonneg fun p _ => mul_nonneg (P.nonneg p) (Nat.cast_nonneg _)

theorem exact_rate (hP : Blocks P A) (i : Fin m) : (exactRates P).rate i = mean P i :=
  (mean_exact hP i).symm

theorem finite_clean_poisson (b : Budget n r m A U) (hA : 0 ≤ A) (hP : Blocks P A)
    (hs : simple P) (μ : Means) :
    eventMass P {p | ¬ CleanSimple p m} ≤ 28 * U^7 / n ∧
    NearLaw P (fun p => inventory p m) (productLaw μ m) (2*drift P μ m + 28*U^7/n) := by
  refine ⟨clean_le b hA hP hs,?_⟩
  have hh : 2*m ≤ 4*m := by omega
  have hb := hP.symmetry.image_bound b.hn hA (b.type_order hA hh)
  exact fun E => (inventory_bound hP hA hb (hh.trans b.order_le) hs μ E).trans (cost_le b hA hP μ)

end Virial.RandomMatching.Inverse.Lift
