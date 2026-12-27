import Virial.ReturnCosts

/-!
# Comparison with the two turn variables of the replay

The complete-group estimate is already in place. At this stage the
weights can be rounded up independently. A coarse sum can additionally
admit a reversal at the seam and use one weight for both types of turn.
-/
noncomputable section
namespace Virial.FirstReturn
open Crystal

variable {X : Type*} [DecidableEq X] {n : ℕ} {M : Model} {w : Wiring X n}
  {a : Disk → ℝ} {o s W : ℝ}

def polynomial (w : Wiring X n) (relax : Bool) (o s : ℝ) (x : Port X n) :
    ℕ → Port X n → ℝ
  | 0, _ => 0
  | k+1, p =>
    let y := w.mate p
    (if ctr y = ctr x ∧ (relax = true ∨ y ≠ x) then 1 else 0) +
      ∑ j ∈ Finset.univ.erase (label y), (if (label y).1 = j.1 then s else o) *
        polynomial w relax o s x k (site (ctr y) j)

theorem words_le_polynomial (w : Wiring X n) (ha : Gauge (n:=n) (M.turns n) a)
    (ho : a (M.turns n).1 ≤ o) (hs : a (M.turns n).2 ≤ s)
    (relax : Bool) (x : Port X n) (k : ℕ) (p : Port X n) :
    words w (M.turns n) a x k p ≤ polynomial w relax o s x k p := by
  induction k generalizing p with
  | zero => simp [words, polynomial]
  | succ k ih =>
    simp only [words, polynomial]
    apply add_le_add
    · split
      next he =>
        have hh : ctr (w.mate p) = ctr x ∧ (relax = true ∨ w.mate p ≠ x) :=
          ⟨he.1, Or.inr he.2⟩
        simp only [if_pos hh, le_refl]
      next => split <;> simp
    · apply Finset.sum_le_sum
      intro j _
      have ht : a (turn (M.turns n) (label (w.mate p)) j) ≤
          if (label (w.mate p)).1 = j.1 then s else o := by
        unfold turn
        split
        · exact hs
        exact ho
      exact mul_le_mul ht (ih _) (words_nn ha _ _ _ _) ((ha.nn _ _).trans ht)

theorem polynomial_test (ha : Gauge (n:=n) (M.turns n) a)
    (ho : a (M.turns n).1 ≤ o) (hs : a (M.turns n).2 ≤ s)
    (relax : Bool) (hw : ∀ (x : Port X n) (k : ℕ), polynomial w relax o s x k x ≤ W) :
    WordBound M w a W :=
  fun x k => (words_le_polynomial w ha ho hs relax x k x).trans (hw x k)

/-- This is the one-variable specialization used for both six-dimensional graphs. -/
theorem uniform_test (ho : mass (M.turns n).1 ≤ o) (hs : mass (M.turns n).2 ≤ s)
    (hw : ∀ (x : Port X n) (k : ℕ), polynomial w true (max o s) (max o s) x k x ≤ W) :
    WordBound M w mass W :=
  polynomial_test (mass_row M n).gauge (ho.trans (le_max_left _ _))
    (hs.trans (le_max_right _ _)) true hw

end Virial.FirstReturn
