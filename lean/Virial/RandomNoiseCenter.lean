import Virial.RandomNoiseKernel

/-! Removing the stationary rank-one contribution from a pair of turn
matrices. The even trace records a full alternating circuit. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open Matrix
variable {X : Type} [Fintype X] [DecidableEq X] {q a : ℝ}
  {P Q M L R : Matrix X X ℝ}

structure Projector (P : Matrix X X ℝ) : Prop where
  square : P * P = P
  trace : P.trace = 1

structure Regular (q : ℝ) (P M : Matrix X X ℝ) : Prop where
  left : P * M = q • P
  right : M * P = q • P

omit [DecidableEq X] in
theorem Regular.compose {s : ℝ} (h : Regular q P L) (g : Regular s P R) :
    Regular (q*s) P (L*R) := by
  constructor
  · rw [← Matrix.mul_assoc,h.left,Matrix.smul_mul,g.left,smul_smul]
  · rw [Matrix.mul_assoc,g.right,Matrix.mul_smul,h.right,smul_smul,mul_comm s]

theorem Regular.power (h : Regular q P M) (k : ℕ) :
    Regular (q^k) P (M^k) := by
  induction k with
  | zero => constructor <;> simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact ih.compose h

omit [DecidableEq X] in
theorem centered_product {s : ℝ} (hP : Projector P)
    (h : Regular q P L) (g : Regular s P R) :
    (L - q • P)*(R - s • P) = L*R - (q*s) • P := by
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,g.left,Matrix.sub_mul,
    h.right,Matrix.smul_mul,hP.square,sub_self,smul_zero,sub_zero,smul_smul]

theorem centered_power (hP : Projector P) (h : Regular q P M) (k : ℕ) (hk : 0 < k) :
    (M - q • P)^k = M^k - q^k • P := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : k = 0
    · simp [he]
    rw [pow_succ,ih (by omega),centered_product hP (h.power k) h,pow_succ,pow_succ]

theorem centered_trace (hP : Projector P) (h : Regular q P L) (g : Regular q P R)
    (k : ℕ) (hk : 0 < k) :
    (((L - q • P)*(R - q • P))^k).trace =
      ((L*R)^k).trace - q^(2*k) := by
  rw [centered_product hP h g,centered_power hP (h.compose g) k hk,Matrix.trace_sub,
    Matrix.trace_smul,hP.trace,smul_eq_mul,mul_one,pow_mul,sq]

theorem interpolation {L' R' : Matrix X X ℝ} (hP : Projector P) (hQ : Projector Q)
    (h : Regular q P L) (g : Regular q P R) (h' : Regular q Q L') (g' : Regular q Q R')
    (hl : L' - q • Q = a • (L - q • P)) (hr : R' - q • Q = a • (R - q • P))
    (k : ℕ) (hk : 0 < k) :
    ((L'*R')^k).trace = (1-a^(2*k))*q^(2*k) + a^(2*k)*((L*R)^k).trace := by
  have he := centered_trace hQ h' g' k hk
  rw [hl,hr,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_pow,Matrix.trace_smul,
    smul_eq_mul,centered_trace hP h g k hk,← sq,← pow_mul] at he
  linarith

end Virial.RandomMatching.Inverse.Noise
