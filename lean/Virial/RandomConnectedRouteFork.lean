import Virial.RandomConnectedMiddle

/-!
# Exact shared-tree laws of ordered scripts
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

namespace Route
variable {X : Type} [Fintype X]

variable (T : X → Bool → X) (D : X → Law X)

def raw (T : X → Bool → X) (D : X → Law X) (x y : X)
    (u v : ℕ) (g : X → X → ℝ) :=
  ∑ a ∈ plans X u, ∑ b ∈ plans X v,
    wt T D x a * wt T D y b * g (finish T x a) (finish T y b) * replay T D x y a b g

def kernel (x : X) : Law (X × X) :=
  Noise.mix (D x) fun z => fixed (T z false,T z true)

theorem push (x : X) (f : X × X → ℝ) : expectation (kernel T D x) f =
    expectation (D x) (fun z => f (T z false,T z true)) := by
  rw [kernel,Noise.mix_sum]
  simp only [fixed_avg]

theorem walk_eq (x : X) (d : ℕ) (f : X → ℝ) :
    Fork.walk (kernel T D) f d x = read T D x d f := by
  induction d generalizing x with
  | zero => rw [read_zero,Fork.walk]
  | succ d ih =>
    rw [Fork.walk,push,read_step]
    simp only [ih]

theorem follow_one (x : X) (a : Plan X) (c : ℝ) : follow T D x a (fun _ => c) = c := by
  induction a generalizing x with
  | nil => rfl
  | cons j a ih =>
    obtain ⟨z,b⟩ := j
    rw [follow,ih,read_const]
    ring

theorem pair_eq (x : X) (d : ℕ) (f g : X → ℝ) :
    Fork.pair (kernel T D) f g d x =
      ∑ a ∈ plans X d, wt T D x a * f (finish T x a) * follow T D x a g := by
  induction d generalizing x with
  | zero => simp [Fork.pair,plans,wt,finish,follow]
  | succ d ih =>
    rw [Fork.pair,push,expand,expectation]
    refine sum_congr rfl fun z _ => ?_
    have sub (b : Bool) :
        ∑ a ∈ plans X d, wt T D x ((z,b)::a) * f (finish T x ((z,b)::a)) *
          follow T D x ((z,b)::a) g =
        (D x).mass z / 4 * (Fork.pair (kernel T D) f g d (T z b) +
          read T D (T z b) d f * read T D (T z (!b)) d g) := by
      rw [ih]
      nth_rw 1 [read]
      rw [sum_mul,← sum_add_distrib,mul_sum]
      refine sum_congr rfl fun a ha => ?_
      rw [wt,finish,follow,(mem_plans.mp ha)]
      ring
    simp only [Fintype.sum_bool,sub,walk_eq,Bool.not_false,Bool.not_true]
    ring

theorem follow_mul (x : X) (a : Plan X) (f : X → ℝ) (c : ℝ) :
    follow T D x a (fun z => f z * c) = follow T D x a f * c := by
  induction a generalizing x with
  | nil => rfl
  | cons j a ih =>
    obtain ⟨z,b⟩ := j
    simp only [follow,ih,read_mul]
    ring

theorem follow_add (x : X) (a : Plan X) (f g : X → ℝ) :
    follow T D x a (fun z => f z + g z) = follow T D x a f + follow T D x a g := by
  induction a generalizing x with
  | nil => rfl
  | cons j a ih =>
    obtain ⟨z,b⟩ := j
    simp only [follow,ih,read_add]
    ring

theorem follow_sum {I : Type} (s : Finset I) (x : X) (a : Plan X) (f : I → X → ℝ) :
    follow T D x a (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, follow T D x a (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [follow_one]
  | @insert i s hi ih =>
    simp only [sum_insert hi,follow_add,ih]

theorem follow_avg (x : X) (d : ℕ) (g : X → ℝ) :
    ∑ a ∈ plans X d, wt T D x a * follow T D x a g = read T D x d g := by
  have hp : ∀ y, Fork.pair (kernel T D) (fun _ => 1) g d y = read T D y d g := by
    induction d with
    | zero => intro y; simp [Fork.pair,read_zero]
    | succ d ih =>
      intro y
      rw [Fork.pair,push,read_step]
      simp only [ih,walk_eq,read_const,one_mul]
      congr 1
      funext z
      ring
  simpa only [pair_eq,mul_one] using hp x

variable {I : Type} [Fintype I]

def contrast (f : I → X → ℝ) (w : I → ℝ) (s t : X) :=
  ∑ i, f i s * f i t * w i

end Route
end Virial.RandomMatching.Connected
