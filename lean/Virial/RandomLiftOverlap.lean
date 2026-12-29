import Virial.RandomLiftMoments
import Virial.RandomCircuitOverlap

/-! Uniform bound for the cost of sharing an edge. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift
open Estimation

variable {n r k i j : ℕ} {P : Law (Pairing n r)} {A : ℝ}

theorem exceptional_bound (hn : 0 < n) (hA : 0 ≤ A) (hb : ImageBound P A k)
    (hk : k ≤ n) (hi : i ≤ k) :
    expectation P (fun p => ((exceptionalPairs p i).card:ℝ)) ≤ base r A ^ k / n := by
  have hh := one_base r hA
  cases i with
  | zero =>
    have h (p : Pairing n r) : exceptionalPairs p 0 = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun s hs => ?_
      obtain ⟨he,hd⟩ := mem_sdiff.mp hs
      have hz := card_eq_zero.mp (mem_eligiblePairs.mp he).1
      exact hd (by simp [hz,mem_doublePairs,DoubleRows])
    simp only [expectation,h,card_empty,Nat.cast_zero,mul_zero,sum_const_zero]
    positivity
  | succ i =>
    refine le_trans (rare_expect ⟨0,hn⟩ hA hb hi hk _ (exceptional_rare _)) ?_
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hh hi) (by positivity)

def jointCost (n r k : ℕ) (A : ℝ) :=
  ((k:ℝ)+1) * ((2:ℝ)^(12*k) * (base r A ^ k / n))

theorem overlap_bound (hn : 0 < n) (hA : 0 ≤ A) (hb : ImageBound P A k)
    (hk : k ≤ n) (hij : i+j ≤ k) :
    expectation P (fun p => ((Overlap.pairs p i j).card:ℝ)) ≤ jointCost n r k A := by
  have hh := one_base r hA
  refine (exp_mono P (fun p => Overlap.pairs_bound p i j)).trans ?_
  simp only [expectation,mul_sum]
  rw [sum_comm]
  have ht (e) (he : e ∈ range (i+j+1)) :
      (∑ p, P.mass p * ∑ s ∈ exceptionalPairs p e, (2:ℝ)^(12*Overlap.excess p s)) ≤
        (2:ℝ)^(12*k) * (base r A ^ k / n) := by
    have he' := (mem_range_succ_iff.mp he).trans hij
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (exceptional_bound hn hA hb hk he')
      (by positivity : 0 ≤ (2:ℝ)^(12*k)))
    rw [expectation,mul_sum]
    refine sum_le_sum fun p _ => ?_
    rw [mul_left_comm ((2:ℝ)^(12*k))]
    refine mul_le_mul_of_nonneg_left ?_ (P.nonneg p)
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun s hs => ?_
    have hc := (mem_eligiblePairs.mp (mem_sdiff.mp hs).1).1
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 12
      ((Nat.sub_le _ _).trans (hc.trans_le he')))
  simp only [mul_sum] at ht
  refine (sum_le_sum ht).trans ?_
  rw [sum_const,nsmul_eq_mul,card_range,jointCost]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hij) (by positivity)

end Virial.RandomMatching.Inverse.Lift
