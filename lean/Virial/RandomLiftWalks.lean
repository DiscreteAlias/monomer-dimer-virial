import Virial.RandomBassDarts
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! Trace as a count of rooted directed closed nonbacktracking words. -/
noncomputable section
open Matrix Finset
open scoped Classical Fin.NatCast
namespace Virial.RandomMatching.Inverse.Lift

variable {X : Type} [Fintype X] [DecidableEq X]

def route (M : Matrix X X ℝ) (x y : X) {k : ℕ} (a : Fin k → X) :=
  ∏ i : Fin (k+1), M (Fin.cons (α := fun _ => X) x a i) (Fin.snoc (α := fun _ => X) a y i)

theorem route_cons (M : Matrix X X ℝ) (x y z : X) {k : ℕ} (a : Fin k → X) :
    route M x y (Fin.cons (α := fun _ => X) z a) = M x z * route M z y a := by
  unfold route
  rw [← Fin.cons_snoc_eq_snoc_cons,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]

theorem sum_cons {k : ℕ} (f : (Fin (k+1) → X) → ℝ) :
    ∑ a, f a = ∑ x, ∑ a : Fin k → X, f (Fin.cons (α := fun _ => X) x a) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => X)),Fintype.sum_prod_type]
  rfl

theorem route_sum (M : Matrix X X ℝ) (x y : X) (k : ℕ) :
    (M^(k+1)) x y = ∑ a : Fin k → X, route M x y a := by
  induction k generalizing x with
  | zero =>
    rw [pow_one,Fintype.sum_unique,route,Fin.prod_univ_one]
    rw [Fin.cons_zero,show (0 : Fin 1) = Fin.last 0 from rfl,Fin.snoc_last]
  | succ k ih =>
    rw [pow_succ',mul_apply,sum_cons]
    simp only [ih,route_cons,mul_sum]

theorem cyc_last (n : ℕ) : Fin.last n + 1 = 0 := by
  have he : Fin.last n = (n : Fin (n+1)) := by ext; simp
  rw [he,← Nat.cast_one (R := Fin (n+1)),← Nat.cast_add,Fin.natCast_self]

theorem cyc_next {n : ℕ} (i : Fin n) : i.castSucc + 1 = i.succ := by
  have he : i.castSucc = (i.val : Fin (n+1)) := by
    ext
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega),Fin.val_castSucc]
  rw [he,← Nat.cast_one (R := Fin (n+1)),← Nat.cast_add]
  ext
  rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega),Fin.val_succ]

theorem trace_words (M : Matrix X X ℝ) (k : ℕ) [NeZero k] :
    (M^k).trace = ∑ a : Fin k → X, ∏ i, M (a i) (a (i+1)) := by
  cases k with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k =>
    rw [Matrix.trace,sum_cons]
    refine sum_congr rfl fun x _ => ?_
    rw [Matrix.diag_apply,route_sum]
    refine sum_congr rfl fun a _ => prod_congr rfl fun i _ => ?_
    congr 1
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [cyc_last,Fin.cons_zero,Fin.snoc_last]
    · rw [cyc_next,Fin.cons_succ,Fin.snoc_castSucc]

variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

def tours (k : ℕ) [NeZero k] :=
  univ.filter fun a : Fin k → G.Dart =>
    ∀ i, (a i).snd = (a (i+1)).fst ∧ (a i).symm ≠ a (i+1)

theorem trace_tours (k : ℕ) [NeZero k] : ((Bass.nonbacktracking G)^k).trace =
    ((tours G k).card:ℝ) := by
  rw [trace_words,tours,← sum_boole]
  refine sum_congr rfl fun a _ => ?_
  split
  · next h => exact prod_eq_one fun i _ => if_pos (h i)
  · next h =>
      obtain ⟨i,hi⟩ := not_forall.mp h
      exact prod_eq_zero (mem_univ i) (if_neg hi)

end Virial.RandomMatching.Inverse.Lift
