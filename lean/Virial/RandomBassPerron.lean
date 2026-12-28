import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Analysis.Matrix.Spectrum

/-! A connected regular simple graph has just one copy of the positive
degree eigenvalue. The argument counts indices in the orthonormal basis. -/
noncomputable section
open Matrix Finset SimpleGraph
open scoped Classical
namespace Virial.RandomMatching.Inverse.Bass

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] (h : (G.adjMatrix ℝ).IsHermitian)

theorem ev_nonzero (i : V) : ∃ v, (h.eigenvectorBasis i) v ≠ 0 := by
  by_contra! ht
  have hv : ⇑(h.eigenvectorBasis i) = 0 := funext ht
  have hh := congrFun (h.star_eigenvectorUnitary_mulVec i) i
  rw [hv, Matrix.mulVec_zero, Pi.zero_apply, Pi.single_eq_same] at hh
  exact zero_ne_one hh

theorem ev_bound (hr : G.IsRegularOfDegree d) (i : V) : |h.eigenvalues i| ≤ (d:ℝ) := by
  obtain ⟨w,hw⟩ := ev_nonzero h i
  obtain ⟨v,_,hm⟩ := exists_max_image univ (fun z => |h.eigenvectorBasis i z|) ⟨w,mem_univ w⟩
  have hp := (abs_pos.mpr hw).trans_le (hm w (mem_univ _))
  have he := congrFun (h.mulVec_eigenvectorBasis i) v
  rw [G.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at he
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_mul, ← he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun j (_ : j ∈ G.neighborFinset v) => hm j (mem_univ _))).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree, hr.degree_eq]

theorem ev_exists (hr : G.IsRegularOfDegree d) [Nonempty V] :
    ∃ i, h.eigenvalues i = (d:ℝ) := by
  let U := (h.eigenvectorUnitary : Matrix V V ℝ)
  let v := Function.const V (1:ℝ)
  have hv : G.adjMatrix ℝ *ᵥ v = (d:ℝ) • v := by
    ext i
    exact G.adjMatrix_mulVec_const_apply_of_regular hr
  have hd : star U * G.adjMatrix ℝ * U = diagonal h.eigenvalues := by
    have ha := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at ha
    simpa only [Matrix.mul_assoc, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using ha
  have hu : U * star U = 1 := h.eigenvectorUnitary.property.2
  have he := congrArg (fun M : Matrix V V ℝ => M *ᵥ (star U *ᵥ v)) hd
  change (star U * G.adjMatrix ℝ * U) *ᵥ (star U *ᵥ v) = diagonal h.eigenvalues *ᵥ (star U *ᵥ v) at he
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc _ U, hu, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul] at he
  by_contra! hh
  have hz : star U *ᵥ v = 0 := by
    funext i
    have ha := congrFun he i
    rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal] at ha
    exact (mul_eq_mul_right_iff.mp ha).resolve_left (Ne.symm (hh i))
  have hc := congrArg (fun x => U *ᵥ x) hz
  simp only [Matrix.mulVec_mulVec, hu, Matrix.one_mulVec, Matrix.mulVec_zero] at hc
  exact one_ne_zero (congrFun hc (Classical.arbitrary V))

theorem ev_unique (hr : G.IsRegularOfDegree d) (hc : G.Connected)
    {i j : V} (hi : h.eigenvalues i = (d:ℝ)) (hj : h.eigenvalues j = (d:ℝ)) :
    i = j := by
  have const (a : V) (ha : h.eigenvalues a = (d:ℝ)) (x y : V) :
      h.eigenvectorBasis a x = h.eigenvectorBasis a y := by
    have hv : G.lapMatrix ℝ *ᵥ ⇑(h.eigenvectorBasis a) = 0 := by
      funext k
      have he := congrFun (h.mulVec_eigenvectorBasis a) k
      rw [G.adjMatrix_mulVec_apply,ha,Pi.smul_apply,smul_eq_mul] at he
      rw [G.lapMatrix_mulVec_apply,hr.degree_eq,he,sub_self,Pi.zero_apply]
    exact (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hv) x y (hc x y)
  obtain ⟨w,hw⟩ := ev_nonzero h j
  have hv : (h.eigenvectorBasis j w) • ⇑(h.eigenvectorBasis i) =
      (h.eigenvectorBasis i w) • ⇑(h.eigenvectorBasis j) := by
    funext k
    rw [Pi.smul_apply, Pi.smul_apply, const i hi k w, const j hj k w, smul_eq_mul,
      smul_eq_mul,mul_comm]
  have hh := congrArg (fun v => star (h.eigenvectorUnitary : Matrix V V ℝ) *ᵥ v) hv
  simp only [Matrix.mulVec_smul,h.star_eigenvectorUnitary_mulVec] at hh
  by_contra he
  have ht := congrFun hh i
  simp [he,Ne.symm he] at ht
  exact hw ht

end Virial.RandomMatching.Inverse.Bass
