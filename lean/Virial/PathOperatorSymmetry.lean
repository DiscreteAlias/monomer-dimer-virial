import Virial.Green

/-!
# Symmetry of the tree operator and the second moment at its root
-/

noncomputable section
open scoped InnerProductSpace ComplexConjugate

namespace Virial.Spectral

variable {V : Type*} [DecidableEq V]

private def wordVector (i : List V) : TreeSpace V := lp.single 2 i 1

private lemma word_inner (i : List V) (f : TreeSpace V) :
    ⟪wordVector i, f⟫_ℂ = f i := by
  simp [wordVector, lp.inner_single_left, RCLike.inner_apply]

private lemma children_wordVector (C : List V → Finset V) (i j : List V) :
    ∑ x ∈ C i, wordVector j (x :: i) = parentTerm C (wordVector i) j := by
  cases j with
  | nil => simp [parentTerm, wordVector, Pi.single_apply]
  | cons y k =>
    by_cases h : i = k
    · subst k
      simp [parentTerm, wordVector, Pi.single_apply]
    · simp [parentTerm, wordVector, Pi.single_apply, h, Ne.symm h]

private lemma conj_parent_wordVector (C : List V → Finset V) (i j : List V) :
    conj (parentTerm C (wordVector i) j) = parentTerm C (wordVector i) j := by
  cases j with
  | nil => simp [parentTerm]
  | cons y k =>
    by_cases h : y ∈ C k <;> by_cases h' : k = i <;>
      simp [parentTerm, wordVector, Pi.single_apply, h, h']

/-- Each parent contribution is the transpose of a child contribution.
Equality on single-word vectors extends by continuity to the whole space. -/
theorem path_map_selfAdjoint (C : List V → Finset V)
    {A : TreeSpace V →L[ℂ] TreeSpace V}
    (ha : ∀ f l, A f l = parentTerm C f l + ∑ x ∈ C l, f (x :: l)) :
    IsSelfAdjoint A := by
  have entry (i j : List V) :
      A (wordVector i) j = parentTerm C (wordVector i) j + parentTerm C (wordVector j) i := by
    rw [ha, children_wordVector]
  have adj (i : List V) : A.adjoint (wordVector i) = A (wordVector i) := by
    apply lp.ext
    funext j
    change A.adjoint (wordVector i) j = A (wordVector i) j
    rw [← word_inner j (A.adjoint (wordVector i)), ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm, word_inner, entry, entry, map_add, conj_parent_wordVector,
      conj_parent_wordVector, add_comm]
  change A.adjoint = A
  refine lp.ext_continuousLinearMap ENNReal.ofNat_ne_top fun i => ?_
  apply ContinuousLinearMap.ext
  intro c
  change A.adjoint (lp.single 2 i c) = A (lp.single 2 i c)
  have hc : (lp.single 2 i c : TreeSpace V) = c • wordVector i := by
    simpa [wordVector, smul_eq_mul] using
      lp.single_smul (E := fun _ : List V => ℂ) 2 i c (1 : ℂ)
  rw [hc, map_smul, map_smul, adj]

/-- Two steps return to the empty list in exactly one way per root edge. -/
theorem path_map_root_norm {n : ℕ} (C : List V → Finset V) (hr : (C []).card = n + 1)
    {A : TreeSpace V →L[ℂ] TreeSpace V}
    (ha : ∀ f l, A f l = parentTerm C f l + ∑ x ∈ C l, f (x :: l)) :
    ‖A (root V)‖ ^ 2 = (n : ℝ) + 1 := by
  have hs := path_map_selfAdjoint C ha
  have eval : A (A (root V)) [] = (n : ℂ) + 1 := by
    rw [ha]
    simp only [parentTerm, zero_add]
    calc
      _ = ∑ _x ∈ C [], (1 : ℂ) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [ha]
        simp [parentTerm, hx, root, Pi.single_apply]
      _ = _ := by simp [hr]
  rw [A.apply_norm_sq_eq_inner_adjoint_right, hs.adjoint_eq, ContinuousLinearMap.comp_apply]
  change (⟪wordVector ([] : List V), A (A (root V))⟫_ℂ).re = _
  rw [word_inner, eval]
  simp

end Virial.Spectral
