import Virial.RandomConnectedPath

/-!
# Ordered binary readings of a replacement tree

Each step records the actual incoming port and then a binary choice of
exit. The second reading conditional on the first averages two cases:
matching the bit and continuing on the common tree, or separating.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

namespace Route
variable {X : Type} [Fintype X]

abbrev Plan (X : Type) := List (X × Bool)

def plans (X : Type) [Fintype X] : ℕ → Finset (Plan X)
  | 0 => {[]}
  | d+1 => ((univ : Finset (X × Bool)) ×ˢ plans X d).image fun a => a.1 :: a.2

theorem mem_plans {d : ℕ} {a : Plan X} : a ∈ plans X d ↔ a.length = d := by
  induction d generalizing a with
  | zero => simp [plans]
  | succ d ih =>
    cases a <;> simp [plans,ih]

theorem expand (d : ℕ) (f : Plan X → ℝ) :
    ∑ a ∈ plans X (d+1), f a =
      ∑ z : X, ∑ b : Bool, ∑ a ∈ plans X d, f ((z,b)::a) := by
  have hi : Function.Injective (fun a : (X × Bool) × Plan X => a.1 :: a.2) := by
    rintro ⟨x,a⟩ ⟨y,c⟩ h
    simpa using h
  rw [plans,sum_image_of_injective _ hi,sum_product,Fintype.sum_prod_type]

variable (T : X → Bool → X) (D : X → Law X)

def finish : X → Plan X → X
  | x, [] => x
  | _, (z,b)::a => finish (T z b) a

def wt : X → Plan X → ℝ
  | _, [] => 1
  | x, (z,b)::a => (D x).mass z / 2 * wt (T z b) a

def read (x : X) (d : ℕ) (f : X → ℝ) :=
  ∑ a ∈ plans X d, wt T D x a * f (finish T x a)

def follow : X → Plan X → (X → ℝ) → ℝ
  | x, [], f => f x
  | _, (z,b)::a, f => (follow (T z b) a f + read T D (T z (!b)) a.length f) / 2

theorem wt_nn (x : X) (a : Plan X) : 0 ≤ wt T D x a := by
  induction a generalizing x with
  | nil => simp [wt]
  | cons h a ih =>
    obtain ⟨z,b⟩ := h
    rw [wt]
    exact mul_nonneg (div_nonneg ((D x).nonneg z) (by norm_num)) (ih _)

theorem read_zero (x : X) (f : X → ℝ) : read T D x 0 f = f x := by
  simp [read,plans,wt,finish]

theorem read_step (x : X) (d : ℕ) (f : X → ℝ) :
    read T D x (d+1) f = expectation (D x) fun z =>
      (read T D (T z false) d f + read T D (T z true) d f) / 2 := by
  unfold read
  rw [expand,expectation]
  refine sum_congr rfl fun z _ => ?_
  simp only [Fintype.sum_bool,wt,finish,← mul_assoc]
  simp only [mul_assoc, ← mul_sum]
  ring

theorem avg_const {Y : Type} [Fintype Y] (P : Law Y) (c : ℝ) :
    expectation P (fun _ => c) = c := by rw [expectation,← sum_mul,Lift.total,one_mul]

theorem read_const (x : X) (d : ℕ) (c : ℝ) : read T D x d (fun _ => c) = c := by
  induction d generalizing x with
  | zero => rw [read_zero]
  | succ d ih =>
    rw [read_step]
    simp only [ih,avg_const]
    ring

theorem read_mono (x : X) (d : ℕ) {f g : X → ℝ} (h : ∀ z, f z ≤ g z) :
    read T D x d f ≤ read T D x d g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h _) (wt_nn _ _ _ _)

theorem read_le (x : X) (d : ℕ) {f : X → ℝ} {c : ℝ} (h : ∀ z, f z ≤ c) :
    read T D x d f ≤ c :=
  (read_mono T D x d h).trans_eq (read_const T D x d c)

theorem read_nn (x : X) (d : ℕ) {f : X → ℝ} (h : ∀ z, 0 ≤ f z) :
    0 ≤ read T D x d f :=
  (read_const T D x d 0).symm.le.trans (read_mono T D x d h)

theorem follow_nn (x : X) (a : Plan X) {f : X → ℝ} (h : ∀ z, 0 ≤ f z) :
    0 ≤ follow T D x a f := by
  induction a generalizing x with
  | nil => exact h x
  | cons h' a ih =>
    obtain ⟨z,b⟩ := h'
    rw [follow]
    exact div_nonneg (add_nonneg (ih _) (read_nn _ _ _ _ h)) (by norm_num)

end Route
end Virial.RandomMatching.Connected
