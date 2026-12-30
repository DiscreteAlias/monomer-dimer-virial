import Virial.RandomConnectedTurnRows

/-!
# Edge and vertex sums on the two sides of a cubic base
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

abbrev V := Fin 22
abbrev E := Fin 66
abbrev F := Fin 3
abbrev Layout := Bool → (V × F ≃ E)

def size {X : Type} [Fintype X] (x : X → ℝ) := ∑ i, (x i)^2
def ip {X : Type} [Fintype X] (x y : X → ℝ) := ∑ i, x i * y i

theorem size_nn {X : Type} [Fintype X] (x : X → ℝ) : 0 ≤ size x :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem ip_swap {X : Type} [Fintype X] (x y : X → ℝ) : ip x y = ip y x := by
  simp only [ip,mul_comm]

theorem coord {X : Type} [Fintype X] (x : X → ℝ) (i : X) : (x i)^2 ≤ size x :=
  single_le_sum (f := fun j => (x j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem three (x : F → ℝ) : (∑ i, x i)^2 ≤ 3 * ∑ i, (x i)^2 := by
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 0 - x 1),sq_nonneg (x 0 - x 2),sq_nonneg (x 1 - x 2)]

variable (G : Layout) (s : Bool)

def gather (f : E → ℝ) (i : V) := ∑ j : F, f (G s (i,j))
def liftRow (x : V → ℝ) (e : E) := x ((G s).symm e).1
def cross (x : V → ℝ) := gather G (!s) (liftRow G s x)
def branch (f : E → ℝ) (e : E) := liftRow G s (gather G s f) e - f e

theorem enumerate_edges (f : E → ℝ) :
    ∑ e, f e = ∑ i : V, ∑ j : F, f (G s (i,j)) := by
  rw [← (G s).sum_comp f,Fintype.sum_prod_type]

theorem gather_total (f : E → ℝ) : ∑ i, gather G s f i = ∑ e, f e :=
  (enumerate_edges G s f).symm

theorem lift_total (x : V → ℝ) : ∑ e, liftRow G s x e = 3 * ∑ i, x i := by
  rw [enumerate_edges G s]
  simp [liftRow,F,mul_sum]

theorem gather_lift (x : V → ℝ) (i : V) :
    gather G s (liftRow G s x) i = 3*x i := by
  simp [gather,liftRow,F]

theorem gather_size (f : E → ℝ) : size (gather G s f) ≤ 3*size f := by
  unfold size
  rw [enumerate_edges G s (fun e => (f e)^2),mul_sum]
  exact sum_le_sum fun i _ => three (fun j => f (G s (i,j)))

theorem lift_size (x : V → ℝ) : size (liftRow G s x) = 3 * size x :=
  lift_total G s (fun i => (x i)^2)

theorem cross_size (x : V → ℝ) : size (cross G s x) ≤ 9*size x := by
  have h := gather_size G (!s) (liftRow G s x)
  rw [lift_size] at h
  unfold cross
  linarith only [h]

theorem dual (x : V → ℝ) (f : E → ℝ) :
    ip x (gather G s f) = ip (liftRow G s x) f := by
  unfold ip
  rw [enumerate_edges G s (fun e => liftRow G s x e * f e)]
  simp [gather,mul_sum,liftRow]

theorem transpose (x y : V → ℝ) : ip x (cross G s y) = ip y (cross G (!s) x) := by
  simp only [cross,Bool.not_not,dual]
  exact ip_swap _ _

theorem branch_total (f : E → ℝ) :
    ∑ e, branch G s f e = 2 * ∑ e, f e := by
  simp only [branch,sum_sub_distrib,lift_total,gather_total]
  ring

theorem branch_size (f : E → ℝ) : size (branch G s f) ≤ 4 * size f := by
  have h : size (branch G s f) = size f + size (gather G s f) := by
    have hi := dual G s (gather G s f) f
    have hz : ip (gather G s f) (gather G s f) = size (gather G s f) := by
      simp only [ip,size,sq]
    rw [hz] at hi
    calc
      _ = size (liftRow G s (gather G s f)) - 2 * ip (liftRow G s (gather G s f)) f + size f := by
        simp only [size,ip,branch,mul_sum,← sum_sub_distrib,← sum_add_distrib]
        exact sum_congr rfl fun e _ => by ring
      _ = _ := by rw [lift_size,← hi]; ring
  rw [h]
  linarith only [gather_size G s f]

end Window
end Virial.RandomMatching.Connected
