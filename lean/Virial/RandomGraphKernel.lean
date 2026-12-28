import Virial.RandomGraphTable
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Sampling a labelled graph given the observed Poisson prefix

Encoding a graph by a finite index uses the discrete measurable space
on that index. On a zero-mass column the conditional distribution is
arbitrary. We use the code of the empty graph there and at sizes
where the table has not yet acquired the required marginals.
-/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Inventory

variable {n m r : ℕ} {T : GraphTable n m}

abbrev Code (n : ℕ) := Fin (Fintype.card (Adj n))

def decode (n : ℕ) : Code n ≃ Adj n := (Fintype.equivFin (Adj n)).symm

private theorem column_sum (ht : GraphMarginals r T) {v : Vector m} (hv : 0 < poisson r m v) :
    ∑ a : Code n, ENNReal.ofReal (T (decode n a) v / poisson r m v) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun a _ => div_nonneg (ht.nonneg (decode n a) v) hv.le), ← sum_div,
    Equiv.sum_comp (decode n) (fun A => T A v), ht.cols,div_self hv.ne',
    ENNReal.ofReal_one]

def kernel (r : ℕ) (T : GraphTable n m) (v : Vector m) : PMF (Code n) :=
  if h : GraphMarginals r T ∧ 0 < poisson r m v then
    PMF.ofFintype _ (column_sum h.1 h.2)
  else PMF.pure ((decode n).symm (fun _ => ∅))

theorem kernel_atom (ht : GraphMarginals r T) (v : Vector m) (a : Code n) :
    ENNReal.ofReal (poisson r m v) * kernel r T v a = ENNReal.ofReal (T (decode n a) v) := by
  have hx : T (decode n a) v ≤ poisson r m v := by
    rw [← ht.cols]
    exact single_le_sum (f := fun A => T A v) (fun A _ => ht.nonneg A v) (mem_univ _)
  have hp := (ht.nonneg (decode n a) v).trans hx
  rcases hp.eq_or_lt with h | h
  · have h₀ : T (decode n a) v = 0 := le_antisymm (hx.trans h.ge) (ht.nonneg _ _)
    rw [← h, h₀, ENNReal.ofReal_zero,zero_mul]
  · rw [kernel,dif_pos ⟨ht,h⟩,PMF.ofFintype_apply,← ENNReal.ofReal_mul h.le,
      mul_div_cancel₀ _ h.ne']

end Virial.RandomMatching.Inventory
