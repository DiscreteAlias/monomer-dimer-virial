import Virial.RandomNoiseRepetitions

/-! The unrestricted cycle sum is a trace of two finite matrices of
successive types at a vertex. Dangling labels give zero rows. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open Matrix
open scoped Fin.NatCast
variable {n r d k : ℕ} [NeZero k] {u v : Stub n r → Fin d}

def source (u : Stub n r → Fin d) (a : Turn n r → Stub n r) :
    Matrix (Turn n r) (Fin d) ℝ :=
  Matrix.of fun x i => if u (a x) = i then 1 else 0

def dest (u : Stub n r → Fin d) (a : Turn n r → Stub n r) :
    Matrix (Fin d) (Turn n r) ℝ :=
  Matrix.of fun i x => if i = u (a x) then (pop u i)⁻¹ else 0

def table (u : Stub n r → Fin d) := dest u enter * source u leave

theorem turn_step (a : Turn n r → Stub n r) (s t : Turn n r) :
    (source u a * dest v a) s t = edge u v (a s) (a t) := by
  simp only [Matrix.mul_apply,source,dest,Matrix.of_apply,ite_mul,one_mul,zero_mul,
    sum_ite_eq,mem_univ,if_true]
  by_cases h : u (a s) = v (a t)
  · simp [edge,h]
  · simp [edge,h]

def reverse (t : Turn n r) : Turn n r :=
  ⟨t.1,(t.2.val.2,t.2.val.1),Ne.symm t.2.property⟩

def flipping (n r : ℕ) : Equiv.Perm (Turn n r) :=
  ⟨reverse,reverse,fun _ => rfl,fun _ => rfl⟩

theorem turn_reverse (u : Stub n r → Fin d) :
    dest u leave * source u enter = table u := by
  ext i j
  unfold table
  rw [Matrix.mul_apply,Matrix.mul_apply,← Equiv.sum_comp (flipping n r)]
  rfl

theorem turn_return (ha : ∀ i, pop u i = pop v i) (s t : Turn n r) :
    (source v leave * dest u leave) t s = edge u v (leave s) (leave t) := by
  rw [turn_step,edge,edge]
  by_cases h : u (leave s) = v (leave t)
  · rw [if_pos h,if_pos h.symm,ha,h]
  · rw [if_neg h,if_neg (Ne.symm h)]

theorem trace_move {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (A : Matrix X Y ℝ) (B : Matrix Y X ℝ) :
    ((A*B)^k).trace = ((B*A)^k).trace := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  have h (i : ℕ) : (A*B)^i * A = A * (B*A)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',pow_succ',Matrix.mul_assoc,ih]
      simp only [Matrix.mul_assoc]
  rw [hj,pow_succ,← Matrix.mul_assoc,h,Matrix.trace_mul_comm,pow_succ',← Matrix.mul_assoc]

theorem trace_full (ha : ∀ i, pop u i = pop v i) :
    ((table v * table u)^k).trace = full u v k := by
  let A := source u enter
  let B := dest v enter
  let C := source v leave
  let D := dest u leave
  have h : ((table v * table u)^k).trace = (((A*B)*(C*D))^k).trace := by
    have he : D*A = table u := turn_reverse u
    change (((B*C)*table u)^k).trace = _
    rw [← he, ← Matrix.mul_assoc, ← trace_move A ((B*C)*D)]
    simp only [Matrix.mul_assoc]
  rw [h,trace_words,full]
  refine sum_congr rfl fun s _ => ?_
  have hm (i j) : (A*B*(C*D)) i j = ∑ z, (A*B) i z * (C*D) z j := Matrix.mul_apply
  simp only [hm]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun t _ => prod_congr rfl fun i _ => ?_
  exact congrArg₂ (· * ·) (turn_step enter (s i) (t i)) (turn_return ha (s (i+1)) (t i))

end Virial.RandomMatching.Inverse.Noise
