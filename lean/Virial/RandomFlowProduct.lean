import Virial.RandomImmigration
import Virial.RandomPoissonInventory

/-!
# Product interpolation on a finite set of count vectors

The derivative of an event probability is a finite sum of products
with a single kernel replaced by its signed first difference. A birth
in the initial state introduces one more signed difference, with a
factor 1-u. The two coordinates may coincide.
-/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Stein.Flow

variable {k : ℕ}

def row (a : Fin k → ℝ) (x : Counts (Fin k)) (u : ℝ) (l : Fin k) : ℕ → ℝ :=
  K (a l) u (x l)

def changed (i : Fin k) (f : Fin k → ℕ → ℝ) (l : Fin k) : ℕ → ℝ :=
  if l = i then D (f l) else f l

def H (a : Fin k → ℝ) (S : Finset (Counts (Fin k))) (x : Counts (Fin k)) (u : ℝ) : ℝ :=
  ∑ y ∈ S, ∏ l, row a x u l (y l)

def J (a : Fin k → ℝ) (S : Finset (Counts (Fin k))) (i : Fin k)
    (x : Counts (Fin k)) (u : ℝ) : ℝ :=
  ∑ y ∈ S, ∏ l, changed i (row a x u) l (y l)

theorem H_zero (a : Fin k → ℝ) (S : Finset (Counts (Fin k))) (x : Counts (Fin k)) :
    H a S x 0 = if x ∈ S then 1 else 0 := by
  have hz (y : Counts (Fin k)) (hy : y ≠ x) : (∏ l, row a x 0 l (y l)) = 0 := by
    obtain ⟨i,hi⟩ := not_forall.mp (show ¬∀ i, y i = x i from fun h => hy (funext h))
    exact prod_eq_zero (mem_univ i) ((K_zero (a i) (x i) (y i)).trans (if_neg hi))
  unfold H
  by_cases h : x ∈ S
  · rw [if_pos h, sum_eq_single_of_mem x h]
    · simp [row,K_zero]
    · exact fun y _ hy => hz y hy
  · rw [if_neg h]
    exact sum_eq_zero fun y hy => hz y (by intro e; exact h (e ▸ hy))

theorem H_one (a : Fin k → ℝ) (S : Finset (Counts (Fin k))) (x : Counts (Fin k)) :
    H a S x 1 = ∑ y ∈ S, Inventory.productMass a y := by
  simp only [H,row,K_one,Inventory.productMass]

theorem J_continuous (a : Fin k → ℝ) (S : Finset (Counts (Fin k))) (i : Fin k)
    (x : Counts (Fin k)) : Continuous (J a S i x) := by
  unfold J
  refine continuous_finset_sum S (fun y _ => continuous_finset_prod univ (fun l _ => ?_))
  by_cases hl : l = i
  · simp only [changed,if_pos hl,row]
    exact D_continuous _ _ _
  · simp only [changed,if_neg hl,row]
    exact K_continuous _ _ _

private theorem prod_changed (i : Fin k) (f : Fin k → ℕ → ℝ) (y : Counts (Fin k)) :
    (∏ l, changed i f l (y l)) = D (f i) (y i) * ∏ l ∈ univ.erase i, f l (y l) := by
  rw [← mul_prod_erase _ _ (mem_univ i)]
  have he : changed i f i = D (f i) := if_pos rfl
  rw [he]
  apply congrArg (fun z => D (f i) (y i) * z)
  refine prod_congr rfl fun l hl => ?_
  rw [changed, if_neg (mem_erase.mp hl).1]

private theorem term_deriv (a : Fin k → ℝ) (x y : Counts (Fin k)) (u : ℝ) :
    HasDerivAt (fun t => ∏ l, row a x t l (y l))
      (∑ i, (a i * (∏ l, changed i (row a x u) l (y l)) -
        (x i:ℝ) * (∏ l, changed i (row a (death x i) u) l (y l)))) u := by
  let g := fun i => a i * D (K (a i) u (x i)) (y i) -
    (x i:ℝ) * D (K (a i) u (x i - 1)) (y i)
  have hd := HasDerivAt.fun_finset_prod (u := univ)
    (f := fun i t => row a x t i (y i)) (f' := g) (x := u)
    (fun i _ => K_deriv (a i) u (x i) (y i))
  convert hd using 1
  refine sum_congr rfl fun i _ => ?_
  have he : (∏ l ∈ univ.erase i, row a (death x i) u l (y l)) =
      ∏ l ∈ univ.erase i, row a x u l (y l) := by
    refine prod_congr rfl fun l hl => ?_
    simp only [row,death,putAt,if_neg (mem_erase.mp hl).1]
  have hi : row a (death x i) u i = K (a i) u (x i - 1) := by
    simp only [row,death,putAt,if_pos rfl]
  rw [prod_changed,prod_changed,he,hi,smul_eq_mul]
  unfold g row
  ring

theorem H_deriv (a : Fin k → ℝ) (S : Finset (Counts (Fin k))) (x : Counts (Fin k))
    (u : ℝ) :
    HasDerivAt (H a S x)
      (∑ i, (a i * J a S i x u - (x i:ℝ) * J a S i (death x i) u)) u := by
  let g := fun y : Counts (Fin k) => ∑ i, (a i * (∏ l, changed i (row a x u) l (y l)) -
    (x i:ℝ) * (∏ l, changed i (row a (death x i) u) l (y l)))
  have hd : HasDerivAt (H a S x) (∑ y ∈ S, g y) u :=
    HasDerivAt.fun_sum (A := fun y t => ∏ l, row a x t l (y l)) (A' := g)
      (u := S) (x := u) (fun y _ => term_deriv a x y u)
  have he : (∑ y ∈ S, g y) = ∑ i, (a i * J a S i x u -
      (x i:ℝ) * J a S i (death x i) u) := by
    unfold g J
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  rw [← he]
  exact hd

private theorem term_birth (a : Fin k → ℝ) (i j : Fin k) (x y : Counts (Fin k)) (u : ℝ) :
    (∏ l, changed i (row a (birth x j) u) l (y l)) -
      (∏ l, changed i (row a x u) l (y l)) =
    (1-u) * ∏ l, changed j (changed i (row a x u)) l (y l) := by
  let F := changed i (row a x u)
  let G := changed i (row a (birth x j) u)
  have he : (∏ l ∈ univ.erase j, G l (y l)) = ∏ l ∈ univ.erase j, F l (y l) := by
    refine prod_congr rfl fun l hl => ?_
    simp only [F,G,changed,row,birth,putAt,if_neg (mem_erase.mp hl).1]
  have hj : G j (y j) = F j (y j) + (1-u) * D (F j) (y j) := by
    by_cases h : j = i
    · simp only [F,G,changed,row,birth,putAt,if_pos rfl,if_pos h]
      exact D_succ _ _ _ _
    · simp only [F,G,changed,row,birth,putAt,if_pos rfl,if_neg h]
      exact K_succ _ _ _ _
  change (∏ l, G l (y l)) - (∏ l, F l (y l)) = (1-u) * ∏ l, changed j F l (y l)
  rw [prod_changed j F y, ← mul_prod_erase univ (fun l => G l (y l)) (mem_univ j),
    ← mul_prod_erase univ (fun l => F l (y l)) (mem_univ j), he, hj]
  ring

theorem J_birth (a : Fin k → ℝ) (S : Finset (Counts (Fin k))) (i j : Fin k)
    (x : Counts (Fin k)) (u : ℝ) :
    J a S i (birth x j) u - J a S i x u =
      (1-u) * ∑ y ∈ S, ∏ l, changed j (changed i (row a x u)) l (y l) := by
  unfold J
  rw [← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun y _ => term_birth a i j x y u

end Virial.RandomMatching.Stein.Flow
