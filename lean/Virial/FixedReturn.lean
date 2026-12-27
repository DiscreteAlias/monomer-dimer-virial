import Virial.CertifiedReturns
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

open Crystal FirstReturn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]
  {M : Model} {a : Disk → ℝ} {O S Q : ℕ}

theorem subcritical (d : ℕ) (h : d * max O S < Q) :
    (d:ℝ) * max ((O:ℝ)/Q) ((S:ℝ)/Q) < 1 := by
  have hq : 0 < Q := (Nat.zero_le _).trans_lt h
  rw [max_scale _ _ _ hq, ← mul_div_assoc, div_lt_one (by positivity)]
  exact_mod_cast h

theorem four_scaled {q : Color 3 → E} (hq : Gram q) (ha : Gauge (n:=3) (M.turns 3) a)
    (ho : a (M.turns 3).1 ≤ (O:ℝ)/Q) (hs : a (M.turns 3).2 ≤ (S:ℝ)/Q)
    (hsub : 5 * max O S < Q) :
    WordBound M (wiring q) a
      ((total 3 8 319256382 sharp fourRows O S Q : ℝ)/Q) := by
  have hr : 5 * max ((O:ℝ)/Q) ((S:ℝ)/Q) < 1 := by
    simpa using subcritical 5 hsub
  intro x k
  exact (four_words hq ha ho hs hr x k).trans
    (total_bound 3 8 319256382 sharp fourRows O S Q (by decide) (by decide) hsub)

theorem lift_scaled (ha : Gauge (n:=3) (M.turns 3) a)
    (ho : a (M.turns 3).1 ≤ (O:ℝ)/Q) (hs : a (M.turns 3).2 ≤ (S:ℝ)/Q)
    (hsub : 5 * max O S < Q) :
    WordBound M Hex.wiring a
      ((total 3 8 34302222 flat liftRows O S Q : ℝ)/Q) := by
  have hr : 5 * max ((O:ℝ)/Q) ((S:ℝ)/Q) < 1 := by
    simpa using subcritical 5 hsub
  intro x k
  exact (lift_words ha ho hs hr x k).trans
    (total_bound 3 8 34302222 flat liftRows O S Q (by decide) (by decide) hsub)

theorem five_scaled {q : Color 4 → E} (hq : Gram q) (ha : Gauge (n:=4) (M.turns 4) a)
    (ho : a (M.turns 4).1 ≤ (O:ℝ)/Q) (hs : a (M.turns 4).2 ≤ (S:ℝ)/Q)
    (hsub : 7 * max O S < Q) :
    WordBound M (wiring q) a
      ((total 4 7 231881912 flat fiveRows O S Q : ℝ)/Q) := by
  have hr : 7 * max ((O:ℝ)/Q) ((S:ℝ)/Q) < 1 := by
    simpa using subcritical 7 hsub
  intro x k
  exact (five_words hq ha ho hs hr x k).trans
    (total_bound 4 7 231881912 flat fiveRows O S Q (by decide) (by decide) hsub)

end Virial.Certificate.Fixed
