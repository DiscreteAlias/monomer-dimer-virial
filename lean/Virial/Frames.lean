import Virial.Crystal
import Virial.Examples
import Virial.Dimension
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Simplex frames and the rank of the translation group

Center and rescale the sharp unit blocks to obtain the raw color vectors
of page 3 of `audit/Dimensions.tex`. A subspace containing all their
differences contains a translated copy of the original block. The dimension
bound for that block forces the subspace to be the whole ambient space.
-/

noncomputable section
open scoped InnerProductSpace

namespace Virial.Crystal
open Virial.BlockGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} {x y : Fin n → E} {o : E}

private def port (x y : Fin n → E) (i : Color n) : E :=
  if i.1 then y i.2 else x i.2

private def frame (x y : Fin n → E) (o : E) (i : Color n) : E :=
  Real.sqrt 2 • (port x y i - o)

private theorem scaled_inner (a b : E)
    (ha : ‖a - o‖ ^ 2 = 1 / 2) (hb : ‖b - o‖ ^ 2 = 1 / 2) :
    ⟪Real.sqrt 2 • (a - o), Real.sqrt 2 • (b - o)⟫_ℝ = 1 - ‖a - b‖ ^ 2 := by
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have h := norm_sub_sq_real (a - o) (b - o)
  rw [sub_sub_sub_cancel_right, ha, hb] at h
  linarith only [h]

private theorem half_entry (hn : 1 < n) (hx : OptimalHalf x o) (i j : Fin n) :
    1 - ‖x i - x j‖ ^ 2 = if i = j then 1 else -1 / ((n : ℝ) - 1) := by
  by_cases hij : i = j
  · simp [hij]
  rw [if_neg hij, hx.equidistant i j hij, optSq]
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  calc
    _ = ((n : ℝ) - 1) / ((n : ℝ) - 1) - (n : ℝ) / ((n : ℝ) - 1) := by
      rw [div_self (sub_pos.mpr hn').ne']
    _ = _ := by rw [← sub_div, sub_right_comm, sub_self, zero_sub]

private theorem frame_gram (hn : 1 < n) (hxy : UnitBlock x y)
    (hx : OptimalHalf x o) (hy : OptimalHalf y o) :
    Gram (frame x y o) := by
  have radius (i : Color n) : ‖port x y i - o‖ ^ 2 = 1 / 2 := by
    rcases i with ⟨b, i⟩
    cases b
    · exact hx.radius i
    · exact hy.radius i
  have hyx : UnitBlock y x := fun i j => (norm_sub_rev _ _).trans (hxy j i)
  intro i j
  unfold frame
  rw [scaled_inner _ _ (radius i) (radius j)]
  rcases i with ⟨b, i⟩
  rcases j with ⟨c, j⟩
  cases b <;> cases c
  · simpa [port] using half_entry hn hx i j
  · simp [port, hxy i j]
  · simp [port, hyx i j]
  · simpa [port] using half_entry hn hy i j

variable [NeZero n] [Module.Finite ℝ E]

private theorem full_of_differences (hn : 1 < n)
    (hd : Module.finrank ℝ E = 2 * (n - 1)) (hxy : UnitBlock x y)
    (hx : SqGap x (optSq n)) (hy : SqGap y (optSq n))
    (o : E) (S : Submodule ℝ E)
    (hS : ∀ i j, frame x y o i - frame x y o j ∈ S) :
    S = ⊤ := by
  have hmem (i : Color n) : port x y i - x 0 ∈ S := by
    have h := hS i (false, 0)
    unfold frame at h
    rw [← smul_sub, sub_sub_sub_cancel_right] at h
    have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 zero_lt_two).ne'
    exact (S.smul_mem_iff_of_isUnit (isUnit_iff_ne_zero.mpr hs)).mp h
  let u : Fin n → S := fun i => ⟨x i - x 0, hmem (false, i)⟩
  let v : Fin n → S := fun i => ⟨y i - x 0, hmem (true, i)⟩
  have huv : UnitBlock u v := by
    intro i j
    change ‖(x i - x 0) - (y j - x 0)‖ = 1
    rw [sub_sub_sub_cancel_right, hxy i j]
  have hu : SqGap u (optSq n) := by
    intro i j hij
    change optSq n ≤ ‖(x i - x 0) - (x j - x 0)‖ ^ 2
    rw [sub_sub_sub_cancel_right]
    exact hx i j hij
  have hv : SqGap v (optSq n) := by
    intro i j hij
    change optSq n ≤ ‖(y i - x 0) - (y j - x 0)‖ ^ 2
    rw [sub_sub_sub_cancel_right]
    exact hy i j hij
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm S.finrank_le
  rw [hd]
  exact dimension_bound hn huv hu hv

private theorem frame_of_block (hn : 1 < n)
    (hd : Module.finrank ℝ E = 2 * (n - 1)) (hxy : UnitBlock x y)
    (hx : SqGap x (optSq n)) (hy : SqGap y (optSq n)) :
    ∃ q : Color n → E, Gram q ∧ Submodule.span ℝ (Set.range q) = ⊤ ∧
      Submodule.span ℝ (period q : Set E) = ⊤ := by
  obtain ⟨o, hxo, hyo⟩ := optimal_block hn hxy hx hy
  refine ⟨frame x y o, frame_gram hn hxy hxo hyo, ?_, ?_⟩
  · apply full_of_differences hn hd hxy hx hy o
    intro i j
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨i, rfl⟩)
      (Submodule.subset_span ⟨j, rfl⟩)
  · apply full_of_differences hn hd hxy hx hy o
    intro i j
    exact Submodule.subset_span (diff_mem _ i j)

/-- The two triangles and their period group both span four-space. -/
theorem frame_four :
    ∃ q : Color 3 → EuclideanSpace ℝ (Fin 4), Gram q ∧
      Submodule.span ℝ (Set.range q) = ⊤ ∧
      Submodule.span ℝ (period q : Set (EuclideanSpace ℝ (Fin 4))) = ⊤ := by
  obtain ⟨x, y, hxy, hx, hy⟩ := k33_example
  exact frame_of_block (by decide) (by simp) hxy hx hy

/-- The two tetrahedra and their period group both span six-space. -/
theorem frame_six :
    ∃ q : Color 4 → EuclideanSpace ℝ (Fin 6), Gram q ∧
      Submodule.span ℝ (Set.range q) = ⊤ ∧
      Submodule.span ℝ (period q : Set (EuclideanSpace ℝ (Fin 6))) = ⊤ := by
  obtain ⟨x, y, hxy, hx, hy⟩ := k44_example
  exact frame_of_block (by decide) (by simp) hxy hx hy

end Virial.Crystal
