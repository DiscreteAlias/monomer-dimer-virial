import Virial.BlockGeometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Single blocks attaining the dimension and separation bounds

Two orthogonal copies of an equilateral triangle give a unit block in
four dimensions. Two copies of a regular tetrahedron give one in six.
The coordinates below use the physical normalization of unit bonds.
-/

noncomputable section

namespace Virial.BlockGeometry

private abbrev Space (m : ℕ) := EuclideanSpace ℝ (Fin m)

variable {m n : ℕ}

/-- Concatenate the coordinate lists of two vectors in orthogonal summands. -/
private def pair (u v : Space m) : Space (m + m) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (@finSumFinEquiv m m)
    (WithLp.toLp 2 (Sum.elim (fun i : Fin m => u i) (fun i : Fin m => v i)))

private theorem pair_dist (u v w z : Space m) :
    ‖pair u v - pair w z‖ ^ 2 = ‖u - w‖ ^ 2 + ‖v - z‖ ^ 2 := by
  unfold pair
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]

private theorem double_simplex (u : Fin n → Space m)
    (hr : ∀ i, ‖u i‖ ^ 2 = 1 / 2) (hg : SqGap u (optSq n)) :
    ∃ x y : Fin n → Space (m + m), UnitBlock x y ∧
      SqGap x (optSq n) ∧ SqGap y (optSq n) := by
  refine ⟨fun i => pair (u i) 0, fun i => pair 0 (u i), ?_, ?_, ?_⟩
  · intro i j
    have h : ‖pair (u i) 0 - pair 0 (u j)‖ ^ 2 = 1 := by
      rw [pair_dist, sub_zero, zero_sub, norm_neg, hr i, hr j]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), h, Real.sqrt_one]
  · intro i j hij
    simpa [pair_dist] using hg i j hij
  · intro i j hij
    simpa [pair_dist] using hg i j hij

private def triangle (r s : ℝ) : Fin 3 → Space 2 :=
  ![!₂[2 * r, 0], !₂[-r, s], !₂[-r, -s]]

private def tetrahedron (r : ℝ) : Fin 4 → Space 3 :=
  ![!₂[r, r, r], !₂[r, -r, -r], !₂[-r, r, -r], !₂[-r, -r, r]]

set_option maxHeartbeats 600000 in
private theorem triangle_data {r s : ℝ} (hr : r ^ 2 = 1 / 8) (hs : s ^ 2 = 3 / 8) :
    (∀ i, ‖triangle r s i‖ ^ 2 = 1 / 2) ∧ SqGap (triangle r s) (optSq 3) := by
  constructor
  · intro i
    fin_cases i <;>
      norm_num [triangle, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        PiLp.toLp_apply, Real.norm_eq_abs, sq_abs] <;>
      linarith only [hr, hs]
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals try exact (hij rfl).elim
    all_goals
      norm_num [triangle, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, optSq]
      linarith only [hr, hs]

private theorem third_coord (x y z : ℝ) : (![x, y, z] : Fin 3 → ℝ) 2 = z := rfl

set_option maxHeartbeats 600000 in
private theorem tetrahedron_data {r : ℝ} (hr : r ^ 2 = 1 / 6) :
    (∀ i, ‖tetrahedron r i‖ ^ 2 = 1 / 2) ∧ SqGap (tetrahedron r) (optSq 4) := by
  constructor
  · intro i
    fin_cases i <;>
      norm_num [tetrahedron, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, third_coord,
        PiLp.toLp_apply, Real.norm_eq_abs, sq_abs] <;>
      linarith only [hr]
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals try exact (hij rfl).elim
    all_goals
      norm_num [tetrahedron, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, third_coord,
        PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, optSq]
      linarith only [hr]

/-- An optimal unit K₃,₃ in exactly four real coordinates. -/
theorem k33_example :
    ∃ x y : Fin 3 → EuclideanSpace ℝ (Fin 4), UnitBlock x y ∧
      SqGap x (optSq 3) ∧ SqGap y (optSq 3) := by
  obtain ⟨hr, hg⟩ := triangle_data
    (Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 8 by norm_num))
    (Real.sq_sqrt (show (0 : ℝ) ≤ 3 / 8 by norm_num))
  exact double_simplex _ hr hg

/-- An optimal unit K₄,₄ in exactly six real coordinates. -/
theorem k44_example :
    ∃ x y : Fin 4 → EuclideanSpace ℝ (Fin 6), UnitBlock x y ∧
      SqGap x (optSq 4) ∧ SqGap y (optSq 4) := by
  obtain ⟨hr, hg⟩ := tetrahedron_data
    (Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 6 by norm_num))
  exact double_simplex _ hr hg

end Virial.BlockGeometry
