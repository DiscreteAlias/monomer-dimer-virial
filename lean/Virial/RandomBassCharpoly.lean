import Virial.RandomBassDet

/-! Polynomial identity for the full dart matrix, including the unit modes. -/
noncomputable section
open Matrix Finset Polynomial SimpleGraph
open scoped Classical
namespace Virial.RandomMatching.Inverse.Bass

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

theorem eval_matrix (M : Matrix V V ℝ) (t : ℝ) :
    M.charpoly.eval t = (t • (1 : Matrix V V ℝ) - M).det := by
  rw [Matrix.eval_charpoly]
  have hs : Matrix.scalar V t = t • (1 : Matrix V V ℝ) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.scalar_apply,Matrix.one_apply,h]
  rw [hs]

theorem reversal_sign (hs : Signs G) : (-(reverse G)).charpoly = (reverse G).charpoly := by
  obtain ⟨s,h₁,h₂⟩ := hs
  let f := fun e : G.Dart => s e.fst
  have hD : diagonal f * diagonal f = 1 := by
    rw [diagonal_mul_diagonal]
    simp [f,h₁]
  have he : diagonal f * reverse G * diagonal f = -reverse G := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.neg_apply]
    by_cases h : i.symm = j
    · subst j
      change s i.fst * (reverse G i i.symm) * s i.snd = _
      rw [h₂ i.fst i.snd i.adj]
      simp [reverse,h₁]
    · simp [reverse,h]
  rw [← he,Matrix.charpoly_mul_comm,← Matrix.mul_assoc,hD,Matrix.one_mul]

theorem reversal_square (hs : Signs G) (hr : G.IsRegularOfDegree d) :
    (reverse G).charpoly ^ 2 = (X^2-1 : Polynomial ℝ)^Fintype.card G.Dart := by
  apply Polynomial.funext
  intro t
  rw [Polynomial.eval_pow,sq,← reversal_sign hs]
  conv_lhs => lhs; rw [reversal_sign hs]
  rw [eval_matrix,eval_matrix,sub_neg_eq_add,← det_mul]
  have he : (t • (1 : Matrix G.Dart G.Dart ℝ) - reverse G) * (t • 1 + reverse G) =
      (t^2-1) • (1 : Matrix G.Dart G.Dart ℝ) := by
    have hsq : reverse G * reverse G = 1 := (incidence G hr).square
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_smul,
      Matrix.mul_one,hsq,smul_add,smul_smul,sub_smul,one_smul,sq]
    abel
  rw [he,det_smul,det_one,mul_one]
  simp


theorem reversal_charpoly (hs : Signs G) (hr : G.IsRegularOfDegree d) :
    (reverse G).charpoly = (X^2-1 : Polynomial ℝ)^G.edgeFinset.card := by
  have he : (reverse G).charpoly ^ 2 = ((X^2-1 : Polynomial ℝ)^G.edgeFinset.card)^2 := by
    rw [reversal_square hs hr,G.dart_card_eq_twice_card_edges,Nat.mul_comm, pow_mul]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · exact h
  · have hm : (X^2-1 : Polynomial ℝ).Monic := by
      simpa using (monic_X_pow_sub_C (1:ℝ) (by decide : (2:ℕ) ≠ 0))
    have hl := (reverse G).charpoly_monic.leadingCoeff
    rw [h,leadingCoeff_neg,(hm.pow _).leadingCoeff] at hl
    norm_num at hl

theorem ihara_bass (hs : Signs G) (hr : G.IsRegularOfDegree d) (hd : 3 ≤ d) :
    (nonbacktracking G).charpoly =
      (X^2-1 : Polynomial ℝ)^(G.edgeFinset.card - Fintype.card V) *
        ∏ i, (X^2 + C ((d:ℝ)-1) - X * C ((hermitian G).eigenvalues i)) := by
  have hcard : Fintype.card V ≤ G.edgeFinset.card := by
    have ht : 2 * Fintype.card V ≤ Fintype.card G.Dart := by
      rw [dart_card G hr,Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
    rw [G.dart_card_eq_twice_card_edges] at ht
    omega
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.Ioi_infinite (1:ℝ)).mono ?_
  intro t ht
  change (nonbacktracking G).charpoly.eval t = Polynomial.eval t _
  have hc : t^2-1 ≠ 0 := by nlinarith [show 1 < t from ht]
  have hu : (incidence G hr).A = G.adjMatrix ℝ := adjacency G
  have hh : (incidence G hr).A.IsHermitian := hu.symm ▸ hermitian G
  have hi := (incidence G hr).reduce_det t hc
  rw [(incidence G hr).det_quad hh,matrix_eq G hr] at hi
  have ha : hh.eigenvalues = (hermitian G).eigenvalues := by
    generalize (incidence G hr).A = A at hh hu ⊢
    subst A
    rfl
  rw [ha,G.dart_card_eq_twice_card_edges] at hi
  have hj : (t • (1 : Matrix G.Dart G.Dart ℝ) - (incidence G hr).J).det =
      (t^2-1)^G.edgeFinset.card := by
    change (t • (1 : Matrix G.Dart G.Dart ℝ) - reverse G).det = _
    rw [← eval_matrix,reversal_charpoly hs hr]
    simp
  rw [hj] at hi
  rw [eval_matrix,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_prod]
  simp only [Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_pow,Polynomial.eval_one,Polynomial.eval_C]
  apply mul_left_cancel₀ (pow_ne_zero (G.edgeFinset.card + Fintype.card V) hc)
  have hex : (t^2-1)^(2*G.edgeFinset.card) =
      (t^2-1)^(G.edgeFinset.card + Fintype.card V) *
        (t^2-1)^(G.edgeFinset.card - Fintype.card V) := by
    rw [← pow_add,show G.edgeFinset.card + Fintype.card V +
      (G.edgeFinset.card - Fintype.card V) = 2*G.edgeFinset.card by omega]
  rw [hex] at hi
  rw [pow_add] at hi ⊢
  linear_combination hi

end Virial.RandomMatching.Inverse.Bass
