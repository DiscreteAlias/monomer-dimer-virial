import Virial.PathOperatorBound
import Virial.PathOperatorSymmetry
import Virial.PathOperatorParity

/-!
# The path tree as a bounded self-adjoint operator
-/

namespace Virial.Spectral

/-- For branching at most `n` off the root and exactly `n + 1` at the root,
the adjacency operator has norm at most `2 * Real.sqrt n`. The squared norm
at the root counts its children, and the root Green function is odd. -/
theorem path_operator {V : Type*} [DecidableEq V] {n : ℕ} (hn : 1 ≤ n)
    (C : List V → Finset V) (hr : (C []).card = n + 1)
    (hc : ∀ x l, (C (x :: l)).card ≤ n) :
    ∃ A : TreeSpace V →L[ℂ] TreeSpace V, IsSelfAdjoint A ∧
      ‖A‖ ≤ 2 * Real.sqrt n ∧ ‖A (root V)‖ ^ 2 = (n : ℝ) + 1 ∧
      (∀ f l, A f l = parentTerm C f l + ∑ x ∈ C l, f (x :: l)) ∧
      (∀ z : ℂ, z.im ≠ 0 → green A (root V) (-z) = -green A (root V) z) := by
  obtain ⟨A, hnorm, ha⟩ := bounded_path_map hn C hr hc
  have hs := path_map_selfAdjoint C ha
  exact ⟨A, hs, hnorm, path_map_root_norm C hr ha, ha, path_green_neg C hs ha⟩

end Virial.Spectral
