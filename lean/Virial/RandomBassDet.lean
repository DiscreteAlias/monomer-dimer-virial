import Virial.RandomBassGraph
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! The Ihara–Bass determinant identity. This is a separate algebraic
check on the trace recurrence used in the recovery proof. -/
noncomputable section
open Matrix Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse.Bass

variable {V D : Type} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D] {q : ℝ}

theorem exchange_det (U : Matrix D V ℝ) (W : Matrix V D ℝ) {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix D D ℝ) - U*W).det * c^Fintype.card V =
      (c • (1 : Matrix V V ℝ) - W*U).det * c^Fintype.card D := by
  have h₁ : c • (1 - (c⁻¹ • U) * W) = c • (1 : Matrix D D ℝ) - U*W := by
    rw [smul_sub,Matrix.smul_mul,smul_smul,mul_inv_cancel₀ hc,one_smul]
  have h₂ : c • (1 - W * (c⁻¹ • U)) = c • (1 : Matrix V V ℝ) - W*U := by
    rw [smul_sub,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ hc,one_smul]
  rw [← h₁,← h₂,det_smul,det_smul,det_one_sub_mul_comm]
  ring

namespace Incidence
variable (G : Incidence V D q)

theorem reduce_det (t : ℝ) (hc : t^2 - 1 ≠ 0) :
    (t • (1 : Matrix D D ℝ) - G.J).det * (t • (1 : Matrix D D ℝ) - G.B).det *
      (t^2-1)^Fintype.card V =
    ((t^2+q) • (1 : Matrix V V ℝ) - t • G.A).det * (t^2-1)^Fintype.card D := by
  have he : (t • (1 : Matrix D D ℝ) - G.J) * (t • (1 : Matrix D D ℝ) - G.B) =
      (t^2-1) • (1 : Matrix D D ℝ) - (t • G.Y - G.X) * G.Xᵀ := by
    rw [B,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_smul,
      Matrix.mul_one,Matrix.mul_sub,← Matrix.mul_assoc,G.back,G.square,smul_sub,smul_smul,
      smul_sub,Matrix.sub_mul,Matrix.smul_mul,sub_smul,one_smul,sq]
    abel
  have ht : (t^2-1) • (1 : Matrix V V ℝ) - G.Xᵀ * (t • G.Y - G.X) =
      (t^2+q) • (1 : Matrix V V ℝ) - t • G.A := by
    rw [Matrix.mul_sub,Matrix.mul_smul,G.regular,sub_smul,add_smul,add_smul,one_smul,A]
    abel
  rw [← det_mul,he,exchange_det _ _ hc,ht]

theorem det_quad (h : G.A.IsHermitian) (t : ℝ) :
    ((t^2+q) • (1 : Matrix V V ℝ) - t • G.A).det =
      ∏ i, ((t^2+q) - t * h.eigenvalues i) := by
  let U := (h.eigenvectorUnitary : Matrix V V ℝ)
  have hu : U.det ≠ 0 := by
    have he : U * star U = 1 := h.eigenvectorUnitary.property.2
    have ht := congrArg Matrix.det he
    rw [det_mul,det_one] at ht
    exact left_ne_zero_of_mul_eq_one ht
  have hm : ((t^2+q) • (1 : Matrix V V ℝ) - t • G.A) * U =
      U * diagonal (fun i => (t^2+q) - t*h.eigenvalues i) := by
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul]
    unfold U
    rw [G.au h]
    ext i j
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_diagonal]
    ring
  have he := congrArg Matrix.det hm
  rw [det_mul,det_mul,det_diagonal,mul_comm U.det] at he
  exact mul_right_cancel₀ hu he

end Incidence
end Virial.RandomMatching.Inverse.Bass
