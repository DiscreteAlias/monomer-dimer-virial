import Virial.RandomBicycleCoreFee
import Virial.RandomBicycleTableVariance

/-! The sum of the common restrictions has polynomial overhead and
rate eight, uniformly in the number of sheets. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle.Explore
open Inverse.Lift Inverse.Estimation Inverse.Bass

variable {h N : ℕ} {F : Base 9}

def coreConstant : ℝ := 48^2 * 2^18 * 3 * (512^2 * 2^4)^2

theorem core_bound (C : Chart F (sheets N) N) (hn : 0 < N) (hh : 1 ≤ h) :
    (∑ a ∈ cores (sheets N) h, baseMass N C.source C.target a) ≤
      coreConstant * (h:ℝ)^9 * 8^h := by
  have he := total_core_price (network C.uniform hn) hn h
  simp only [network_cost] at he
  have hp := yield_pos h N hn
  have hN : (0:ℝ) < N := by positivity
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hd : 0 < denom h := by unfold denom; positivity
  have hc : (denom h)^2 ≤ ((512:ℝ)^2 * (2*h:ℝ)^4)^2 := by
    unfold denom
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)) _
  have hm : pace h h ≤ 3*h*(8:ℝ)^h :=
    mul_le_mul_of_nonneg_right (by linarith : (h:ℝ)+1+h ≤ 3*h) (by positivity)
  have hx : (48:ℝ)^2 * (2^18 * pace h h) * denom h ^ 2 ≤ coreConstant * (h:ℝ)^9 * 8^h := by
    have h0 := pace_pos h h
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ 2^18 by positivity))
      (show (0:ℝ) ≤ 48^2 by positivity)) hc (sq_nonneg _) (by positivity)) ?_
    unfold coreConstant
    exact le_of_eq (by ring)
  refine le_of_mul_le_mul_left (he.trans ?_) (pow_pos hp 2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (sq_nonneg (reward h N)))
  rw [reward_eq,sheets]
  push_cast
  exact le_of_eq (by field_simp; ring)

abbrev Mark (n : ℕ) := Datum n × ℕ

def markTable (n M h : ℕ) := cores n h ×ˢ range (M*h^4)

theorem mark_bound (C : Chart F (sheets N) N) (hn : 0 < N) (hh : 1 ≤ h)
    (M : ℕ) {S : Finset (Mark (sheets N))} (hS : S ⊆ markTable (sheets N) M h)
    (f : Mark (sheets N) → ℝ)
    (hf : ∀ i ∈ S, |f i| ≤ baseMass N C.source C.target i.1) :
    ∑ i ∈ S, |f i| ≤ (M*coreConstant) * (h:ℝ)^13 * 8^h := by
  have h0 (i : Mark (sheets N)) : 0 ≤ baseMass N C.source C.target i.1 :=
    base_nonneg _ _ _ _
  refine le_trans (sum_le_sum hf) ?_
  refine (sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => h0 i)).trans ?_
  simp only [markTable,sum_product,sum_const,nsmul_eq_mul,card_range,← mul_sum]
  push_cast
  refine (mul_le_mul_of_nonneg_left (core_bound C hn hh) (by positivity)).trans ?_
  exact le_of_eq (by ring)

end Virial.RandomMatching.Bicycle.Explore
