import Virial.RandomLiftMoments

/-! Uniform first moment envelope on a window of observed lengths. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift
open Estimation

variable {n r k j m : ℕ} {P : Law (Pairing n r)} {A : ℝ}

theorem eligible_bound (hA : 0 ≤ A) (hk : k ≤ n) (hs : Sparse P A k) (hj : j ≤ k) :
    expectation P (fun p => ((eligiblePairs p j).card:ℝ)) ≤ base r A ^ k := by
  let E := eligibleSets n r j ×ˢ eligibleSets n r j
  have hm : (∑ p, P.mass p * ((eligiblePairs p j).card:ℝ)) =
      ∑ t ∈ E, eventMass P (imageEvent t) := by
    simp only [eligible_card_sum, mul_sum, eventMass, tsum_fintype]
    rw [sum_comm]
    refine sum_congr rfl fun t ht => sum_congr rfl fun p _ => ?_
    by_cases h : p ∈ imageEvent t
    · rw [if_pos h, mul_one, Set.indicator_of_mem h]
    · rw [if_neg h, mul_zero, Set.indicator_of_notMem h]
  have hn : (0:ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos (hj.trans hk)
  have he : (E.card : ℝ) ≤ (n.choose j : ℝ) * ((2:ℝ)^r * 2^r)^j := by
    exact_mod_cast support_pairs r (hj.trans hk)
  rw [expectation,hm]
  refine le_trans ?_ (pow_le_pow_right₀ (one_base r hA) hj)
  apply le_of_mul_le_mul_left _ hn
  rw [mul_sum]
  refine (sum_le_sum (fun t ht => hs j hj t ht)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ A^j)).trans ?_
  rw [mul_assoc,← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hn.le
  unfold base
  linarith [show 0 ≤ ((2:ℝ)^r * 2^r) * A by positivity]


theorem first_nonneg (P : Law (Pairing n r)) (m : ℕ) : 0 ≤ first P m :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => nonneg _ _

theorem first_bound (hP : Blocks P A) (hn : 0 < n) (hA : 0 ≤ A)
    (hk : k ≤ n) (hb : ImageBound P A k) (hm : 2*m ≤ k) :
    first P m ≤ (m:ℝ)*base r A ^ k := by
  have hh (i : Fin m) : mean P i ≤ base r A ^ k := by
    rw [mean_exact hP]
    refine le_trans ?_ (eligible_bound hA hk (ImageBound.sparse hn hA hb) ((len_le i).trans hm))
    exact exp_mono P fun p => Nat.cast_le.mpr (card_le_card (circuits_sub p (lengthOf i)))
  simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,first] using
    sum_le_sum (s := univ) (fun i _ => hh i)

end Virial.RandomMatching.Inverse.Lift
