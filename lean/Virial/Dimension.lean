import Virial.BlockGeometry
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Dimension required by an optimal unit block

Select every port except port zero in each part. Pair each selected vector
from the common centroid with the difference of the corresponding port and
port zero. The resulting matrix is a positive scalar times the identity.
This proves the dimension obstruction on pages 1–2 of `audit/Dimensions.tex`.
-/

noncomputable section
open scoped InnerProductSpace

namespace Virial.BlockGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ}

private theorem four_point (a b c d : E) :
    2 * ⟪a - b, c - d⟫_ℝ =
      ‖a - d‖ ^ 2 + ‖b - c‖ ^ 2 - ‖a - c‖ ^ 2 - ‖b - d‖ ^ 2 := by
  simp only [inner_sub_left, inner_sub_right, norm_sub_sq_real]
  ring

private theorem same_pairing {x : Fin (n + 1) → E} {o : E} (hx : OptimalHalf x o)
    (i j : Fin n) :
    ⟪x i.succ - o, x j.succ - x 0⟫_ℝ = if i = j then optSq (n + 1) / 2 else 0 := by
  have h := four_point (x i.succ) o (x j.succ) (x 0)
  rw [hx.equidistant _ _ (Fin.succ_ne_zero i), norm_sub_rev o (x j.succ),
    norm_sub_rev o (x 0), hx.radius, hx.radius] at h
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    rw [sub_self, norm_zero] at h
    linarith only [h]
  · rw [if_neg hij]
    rw [hx.equidistant _ _ ((Fin.succ_injective n).ne hij)] at h
    linarith only [h]

private theorem cross_pairing {x y : Fin (n + 1) → E} {o : E}
    (hxy : UnitBlock x y) (hy : OptimalHalf y o) (i j : Fin n) :
    ⟪x i.succ - o, y j.succ - y 0⟫_ℝ = 0 := by
  have h := four_point (x i.succ) o (y j.succ) (y 0)
  rw [hxy i.succ 0, hxy i.succ j.succ, norm_sub_rev o (y j.succ),
    norm_sub_rev o (y 0), hy.radius, hy.radius] at h
  linarith only [h]

/-- A diagonal pairing with nonzero diagonal detects every coefficient. -/
private theorem independent_of_pairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v w : ι → E) {r : ℝ} (hr : r ≠ 0)
    (h : ∀ i j, ⟪v i, w j⟫_ℝ = if i = j then r else 0) :
    LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have he : ⟪∑ i, g i • v i, w j⟫_ℝ = g j * r := by
    rw [sum_inner, Finset.sum_eq_single j]
    · rw [real_inner_smul_left, h, if_pos rfl]
    · intro i _ hij
      rw [real_inner_smul_left, h, if_neg hij, mul_zero]
    · simp
  rw [hg, inner_zero_left] at he
  exact (mul_eq_zero.mp he.symm).resolve_right hr

private theorem dimension_succ [Module.Finite ℝ E] {x y : Fin (n + 1) → E}
    (hn : 1 < n + 1) (hxy : UnitBlock x y)
    (hx : SqGap x (optSq (n + 1))) (hy : SqGap y (optSq (n + 1))) :
    2 * n ≤ Module.finrank ℝ E := by
  obtain ⟨o, hxo, hyo⟩ := optimal_block hn hxy hx hy
  have hyx : UnitBlock y x := fun i j => (norm_sub_rev _ _).trans (hxy j i)
  let v : Sum (Fin n) (Fin n) → E :=
    Sum.elim (fun i : Fin n => x i.succ - o) (fun i : Fin n => y i.succ - o)
  let w : Sum (Fin n) (Fin n) → E :=
    Sum.elim (fun i : Fin n => x i.succ - x 0) (fun i : Fin n => y i.succ - y 0)
  have hpair (i j : Sum (Fin n) (Fin n)) :
      ⟪v i, w j⟫_ℝ = if i = j then optSq (n + 1) / 2 else 0 := by
    cases i with
    | inl i =>
      cases j with
      | inl j => simpa [v, w] using same_pairing hxo i j
      | inr j => simpa [v, w] using cross_pairing hxy hyo i j
    | inr i =>
      cases j with
      | inl j => simpa [v, w] using cross_pairing hyx hxo i j
      | inr j => simpa [v, w] using same_pairing hyo i j
  have hn' : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  have hr : 0 < optSq (n + 1) / 2 :=
    div_pos (div_pos (lt_trans zero_lt_one hn') (sub_pos.mpr hn')) zero_lt_two
  have hv := independent_of_pairing v w hr.ne' hpair
  simpa only [Fintype.card_sum, Fintype.card_fin, two_mul] using hv.fintype_card_le_finrank

/-- Any finite-dimensional ambient space realizing the optimal global gap
must have dimension at least twice the dimension of one regular simplex. -/
theorem dimension_bound [Module.Finite ℝ E] {x y : Fin n → E}
    (hn : 1 < n) (hxy : UnitBlock x y)
    (hx : SqGap x (optSq n)) (hy : SqGap y (optSq n)) :
    2 * (n - 1) ≤ Module.finrank ℝ E := by
  cases n with
  | zero => simp
  | succ m => exact dimension_succ hn hxy hx hy

theorem k33_dimension [Module.Finite ℝ E] {x y : Fin 3 → E}
    (hxy : UnitBlock x y) (hx : SqGap x (optSq 3)) (hy : SqGap y (optSq 3)) :
    4 ≤ Module.finrank ℝ E :=
  dimension_bound (by decide : 1 < 3) hxy hx hy

theorem k44_dimension [Module.Finite ℝ E] {x y : Fin 4 → E}
    (hxy : UnitBlock x y) (hx : SqGap x (optSq 4)) (hy : SqGap y (optSq 4)) :
    6 ≤ Module.finrank ℝ E :=
  dimension_bound (by decide : 1 < 4) hxy hx hy

end Virial.BlockGeometry
