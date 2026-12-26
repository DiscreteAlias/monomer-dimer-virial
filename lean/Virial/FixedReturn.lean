import Virial.Estimate
import Virial.ReturnRounding

/-! A scaled integer bound on the whole return sum. -/
namespace Virial.Certificate.Fixed

def total (n h C : ℕ) (m : Mode) (rows : List (List ℕ)) (O S Q : ℕ) :=
  (∑ j ∈ Finset.range h,
    up (numerator m (rows[j]?.getD []) (2*j+1) O S) (Q^(2*j))) +
  tail (2*n-1) h C Q (max O S)

theorem total_bound (n h C : ℕ) (m : Mode) (rows : List (List ℕ)) (O S Q : ℕ)
    (hn : 0 < n) (hh : 0 < h) (hsub : (2*n-1)*max O S < Q) :
    estimate n h C m rows ((O:ℝ)/Q) ((S:ℝ)/Q) ≤ (total n h C m rows O S Q : ℝ) / Q := by
  have hq : 0 < Q := (Nat.zero_le _).trans_lt hsub
  rw [estimate, total, Nat.cast_add, add_div, Nat.cast_sum, Finset.sum_div, max_scale O S Q hq]
  exact add_le_add (Finset.sum_le_sum fun j _ => row_bound m _ j O S Q hq)
    (tail_bound n h C Q _ hn hh hsub)

end Virial.Certificate.Fixed
