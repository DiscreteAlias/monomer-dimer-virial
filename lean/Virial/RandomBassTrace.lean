import Virial.RandomLiftSpectrum
import Mathlib.Analysis.Matrix.Spectrum

/-!
# A trace proof of the regular Ihara--Bass identity

X and Y record initial and final vertices of directed edges. The
involution J reverses an edge. Two consecutive powers eliminate J.
-/
noncomputable section
open Matrix Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse.Bass

variable {V D : Type} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]

structure Incidence (V D : Type) [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (q : ℝ) where
  X : Matrix D V ℝ
  Y : Matrix D V ℝ
  J : Matrix D D ℝ
  flip : J * X = Y
  back : J * Y = X
  square : J * J = 1
  regular : Xᵀ * X = (q+1) • (1 : Matrix V V ℝ)

variable {q : ℝ}

def powerSum (q x : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => x
  | n+2 => powerSum q x (n+1) * x - q * powerSum q x n

namespace Incidence

variable (G : Incidence V D q)

def A := G.Xᵀ * G.Y
def B := G.Y * G.Xᵀ - G.J

theorem bx : G.B * G.X = q • G.Y := by
  rw [B, Matrix.sub_mul, Matrix.mul_assoc, G.regular, Matrix.mul_smul, Matrix.mul_one,
    G.flip, add_smul, one_smul, add_sub_cancel_right]

theorem by_eq : G.B * G.Y = G.Y * G.A - G.X := by
  rw [B, Matrix.sub_mul, Matrix.mul_assoc, G.back, A]

def M (n : ℕ) := G.Xᵀ * (G.B^n * G.Y)
def N (n : ℕ) := G.Xᵀ * (G.B^n * G.X)
def R (n : ℕ) := G.M (n+1) - G.N n

theorem mstep (n : ℕ) : G.M (n+1) = G.M n * G.A - G.N n := by
  rw [M, pow_succ, Matrix.mul_assoc (G.B^n), G.by_eq, Matrix.mul_sub, Matrix.mul_sub, M, N,
    Matrix.mul_assoc, Matrix.mul_assoc]

theorem nstep (n : ℕ) : G.N (n+1) = q • G.M n := by
  rw [N, pow_succ, Matrix.mul_assoc (G.B^n), G.bx, Matrix.mul_smul, Matrix.mul_smul, M]

theorem rstep (n : ℕ) : G.R (n+2) = G.R (n+1) * G.A - q • G.R n := by
  have h : G.N (n+2) = G.N (n+1) * G.A - q • G.N n := by
    rw [G.nstep, G.nstep, G.mstep, smul_sub, Matrix.smul_mul]
  rw [R, G.mstep (n+2), h, R, R, Matrix.sub_mul, smul_sub, G.mstep (n+1)]
  rw [G.nstep n, Matrix.smul_mul]
  conv_rhs => rhs; lhs; rw [G.mstep, smul_sub]
  abel

theorem trace_step (n : ℕ) : (G.B^(n+2)).trace - (G.B^n).trace = (G.R n).trace := by
  have he : G.J * G.B = G.X * G.Xᵀ - 1 := by
    rw [B, Matrix.mul_sub, ← Matrix.mul_assoc, G.back, G.square]
  have hc : (G.B^(n+1)*G.J).trace = (G.N n).trace - (G.B^n).trace := by
    rw [Matrix.trace_mul_comm, pow_succ', ← Matrix.mul_assoc, he, Matrix.sub_mul,
      Matrix.one_mul, Matrix.trace_sub, Matrix.trace_mul_comm _ (G.B^n),
      ← Matrix.mul_assoc, Matrix.trace_mul_comm _ G.Xᵀ, N]
  rw [pow_succ, show G.B^(n+1) * G.B = G.B^(n+1) * (G.Y * G.Xᵀ - G.J) from rfl,
    Matrix.mul_sub, Matrix.trace_sub, hc, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm _ G.Xᵀ, R, M, Matrix.trace_sub]
  ring

theorem rzero : G.R 0 = G.A * G.A - (q+1) • (1 : Matrix V V ℝ) - (q+1) • (1 : Matrix V V ℝ) := by
  rw [R, G.mstep, M, N, pow_zero, Matrix.one_mul, Matrix.one_mul, G.regular, A]

theorem rone : G.R 1 = (G.A * G.A - (q+1) • (1 : Matrix V V ℝ)) * G.A -
    q • G.A - q • G.A := by
  rw [R, G.mstep, G.mstep, G.nstep, M, N, pow_zero, Matrix.one_mul, Matrix.one_mul,
    G.regular, A]

variable (h : G.A.IsHermitian)

include h in
theorem au : G.A * (h.eigenvectorUnitary : Matrix V V ℝ) =
    (h.eigenvectorUnitary : Matrix V V ℝ) * diagonal h.eigenvalues := by
  ext i j
  rw [Matrix.mul_diagonal]
  have ha := congrFun (h.mulVec_eigenvectorBasis j) i
  simpa only [Matrix.mul_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
    Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_comm] using ha

def diff (q x : ℝ) (n : ℕ) := powerSum q x (n+2) - powerSum q x n

theorem diff_rec (q x : ℝ) (n : ℕ) :
    diff q x (n+2) = diff q x (n+1) * x - q * diff q x n := by
  unfold diff
  conv_lhs => lhs; rw [powerSum]
  conv_lhs => rhs; rw [powerSum]
  ring

theorem ru (n : ℕ) :
    G.R n * (h.eigenvectorUnitary : Matrix V V ℝ) =
    (h.eigenvectorUnitary : Matrix V V ℝ) * diagonal (fun i => diff q (h.eigenvalues i) n) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [G.rzero, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc, G.au h,
      ← Matrix.mul_assoc, G.au h, Matrix.smul_mul, Matrix.one_mul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, diff, powerSum]
    ring
  | one =>
    rw [G.rone, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc, G.au h,
      ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_assoc, G.au h,
      ← Matrix.mul_assoc, G.au h, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, G.au h]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, diff, powerSum]
    ring
  | more n ih ih' =>
    rw [G.rstep, Matrix.sub_mul, Matrix.mul_assoc, G.au h, ← Matrix.mul_assoc,
      ih', Matrix.smul_mul, ih]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, diff_rec]
    ring

theorem trace_r (n : ℕ) : (G.R n).trace = ∑ i, diff q (h.eigenvalues i) n := by
  let U := (h.eigenvectorUnitary : Matrix V V ℝ)
  have e : (G.R n * U * star U).trace = (G.R n).trace := by
    unfold U
    rw [Matrix.mul_assoc, h.eigenvectorUnitary.property.2, Matrix.mul_one]
  rw [← e]
  unfold U
  rw [G.ru h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h.eigenvectorUnitary.property.1, Matrix.one_mul, Matrix.trace_diagonal]

theorem even_trace (m : ℕ) :
    (G.B^(2*m)).trace = Fintype.card D - 2*(Fintype.card V:ℝ) +
      ∑ i, powerSum q (h.eigenvalues i) (2*m) := by
  induction m with
  | zero => simp [powerSum]; ring
  | succ m ih =>
    have he := G.trace_step (2*m)
    rw [G.trace_r h, ih] at he
    simp only [diff, sum_sub_distrib] at he
    rw [Nat.mul_succ]
    linarith

end Incidence
end Virial.RandomMatching.Inverse.Bass
