import Virial.RandomFunctions
import Virial.RandomTail

/-!
Pass to the logarithm directly on the finite grid. A low order Newton
polynomial P agrees with the logarithm on the initial segment, so that
exp(f-P)-1 has an exactly vanishing block of low coefficients.
-/

noncomputable section
open Finset Filter Topology

namespace Virial.RandomMatching

/-- Only an upper bound on the original counts and on finitely many
coefficients of the logarithm is required. -/
theorem finite_log_bound {n m : ℕ} {R S M : ℝ}
    (hR : 1 ≤ R) (hS : R < S) (hM : 0 ≤ M)
    (hm : (R/S)^m * (M * Real.exp M) ≤ 1/2)
    (f : ℕ → ℝ) (hf : wt n S (fun i => Real.exp (f i)) ≤ M)
    (hp : wt n S (truncNewton m f) ≤ M) :
    wt n R f ≤ M + 2 := by
  let P := truncNewton m f
  let G := fun i => Real.exp (f i) * Real.exp (-P i)
  have hs := hR.trans hS.le
  have hr := zero_le_one.trans hR
  have hz : ∀ i, i ≤ m → G i = 1 := by
    intro i hi
    dsimp [G, P]
    rw [truncNewton_eval hi, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hg : wt n S G ≤ M * Real.exp M := by
    refine (wt_mul_le n hs _ _).trans (mul_le_mul hf ?_
      (wt_nonneg n (zero_le_one.trans hs) _) hM)
    apply (wt_exp_le n hs _).trans
    rw [wt_neg_eq]
    exact Real.exp_le_exp.mpr hp
  have ht : wt n R (fun i => G i - 1) ≤ 1/2 := by
    have hs' := zero_le_one.trans hs
    exact (weighted_tail hR hS G hz).trans
      ((mul_le_mul_of_nonneg_left hg (pow_nonneg (div_nonneg hr hs') m)).trans hm)
  have he : f = fun i => P i + Real.log (1 + (G i - 1)) := by
    funext i
    rw [show 1 + (G i - 1) = G i by ring]
    dsimp [G]
    rw [← Real.exp_add, Real.log_exp]
    ring
  calc
    _ = wt n R (fun i => P i + Real.log (1 + (G i - 1))) := congrArg (wt n R) he
    _ ≤ _ := (wt_add_le n hr _ _).trans (add_le_add
      ((wt_change_weight n hr hS.le P).trans hp) (wt_log_le n hR _ ht))

end Virial.RandomMatching
