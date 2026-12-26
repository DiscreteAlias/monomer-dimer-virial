import Virial.Transfer
import Virial.ReturnTail

/-! Finite nonbacktracking kernels. The length argument of walk, D and K
counts turns, hence a zero argument means a single edge. -/
noncomputable section
namespace Virial.Certificate.Half
open Crystal
variable {V : Type*} {n : ℕ} (J : V → Color n → V)

def step (F : V → Color n → ℝ) (x : V) (i : Color n) : ℝ :=
  ∑ j : Color n, if i = j then 0 else F (J x i) j

def walk (f : V → ℝ) : ℕ → V → Color n → ℝ
  | 0, x, i => f (J x i)
  | r+1, x, i => step J (walk f r) x i

def D (r : ℕ) (f : V → ℝ) (x : V) : ℝ := ∑ i, walk J f r x i

theorem walk_mono {f g : V → ℝ} (h : ∀ x, f x ≤ g x) (r : ℕ) (x : V) (i : Color n) :
    walk J f r x i ≤ walk J g r x i := by
  induction r generalizing x i with
  | zero => exact h _
  | succ r ih =>
    rw [walk, walk, step, step]
    exact Finset.sum_le_sum fun j _ => by split <;> first | exact le_rfl | apply ih

theorem walk_nn {f : V → ℝ} (h : ∀ x, 0 ≤ f x) (r : ℕ) (x : V) (i : Color n) :
    0 ≤ walk J f r x i := by
  induction r generalizing x i with
  | zero => exact h _
  | succ r ih =>
    rw [walk, step]
    exact Finset.sum_nonneg fun j _ => by split <;> first | exact le_rfl | apply ih

theorem D_nn {f : V → ℝ} (h : ∀ x, 0 ≤ f x) (r : ℕ) (x : V) :
    0 ≤ D J r f x := Finset.sum_nonneg fun i _ => walk_nn J h r x i

theorem D_split {f : V → ℝ} (h : ∀ x, 0 ≤ f x) (r t : ℕ) (x : V) :
    D J (r+t+1) f x ≤ D J r (D J t f) x := by
  apply Finset.sum_le_sum
  intro i _
  induction r generalizing x i with
  | zero =>
    simp only [zero_add, walk, step, D]
    exact Finset.sum_le_sum fun j _ => by split <;> first | exact le_rfl | apply walk_nn J h
  | succ r ih =>
    simp only [Nat.succ_add, walk, step]
    exact Finset.sum_le_sum fun j hj => by split <;> first | exact le_rfl | exact ih _ _ hj

variable [Fintype V] (back : ∀ x i, J (J x i) i = x)
def pair (F G : V → Color n → ℝ) : ℝ := ∑ x, ∑ i, F x i * G (J x i) i

include back in
theorem reverse (F : V → Color n → ℝ) : (∑ x, ∑ i, F (J x i) i) = ∑ x, ∑ i, F x i := by
  rw [Finset.sum_comm, Finset.sum_comm (f := F)]
  apply Finset.sum_congr rfl
  intro i _
  let e : Equiv.Perm V := ⟨fun x => J x i, fun x => J x i, fun x => back x i, fun x => back x i⟩
  exact Equiv.sum_comp e (fun x => F x i)

include back in
theorem pair_comm (F G : V → Color n → ℝ) : pair J F G = pair J G F := by
  unfold pair
  simpa only [back, mul_comm] using reverse J back (fun x i => G x i * F (J x i) i)

include back in
theorem adjoint (F G : V → Color n → ℝ) : pair J (step J F) G = pair J F (step J G) := by
  rw [pair_comm J back]
  simp only [pair, step, back, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j
  · simp [h]
  simp [h, Ne.symm h, mul_comm]

include back in
theorem shift (f g : V → ℝ) (r t : ℕ) :
    pair J (walk J f r) (walk J g t) = pair J (walk J f (r+t)) (walk J g 0) := by
  induction t generalizing r with
  | zero => rfl
  | succ t ih =>
    have hw (u : V → ℝ) (j : ℕ) : walk J u (j+1) = step J (walk J u j) := by
      funext x i; rw [walk]
    rw [hw, ← adjoint J back, ← hw, ih, Nat.succ_add, Nat.add_succ]

include back in
theorem dual (f g : V → ℝ) (r : ℕ) :
    (∑ x, D J r f x * g x) = ∑ x, D J r g x * f x := by
  have h (u v : V → ℝ) :
      (∑ x, D J r u x * v x) = pair J (walk J u r) (walk J v 0) := by
    simp only [pair, walk, back, D, Finset.sum_mul]
  rw [h, h g, pair_comm J back, shift J back, zero_add]

variable [DecidableEq V]
def point (z x : V) : ℝ := if x = z then 1 else 0
omit [Fintype V] in
theorem point_nn (z x : V) : 0 ≤ point z x := by unfold point; split <;> norm_num

def K (r : ℕ) (x y : V) := D J r (point y) x

include back in
theorem K_symm (r : ℕ) (x y : V) : K J r x y = K J r y x := by
  simpa [K, point] using dual J back (point y) (point x) r

include back in
theorem expansion (r : ℕ) (f : V → ℝ) (x : V) :
    D J r f x = ∑ y, K J r x y * f y := by
  simp_rw [K_symm J back r x]
  simpa [K, point] using dual J back f (point x) r

abbrev degree (n : ℕ) : ℝ := Fintype.card (Color n)

include back in
theorem K_row (r : ℕ) (x : V) : ∑ y, K J r x y = degree n * (degree n - 1)^r := by
  have hc (j : ℕ) (v : V) (i : Color n) :
      walk J (fun _ => 1) j v i = (degree n - 1)^j := by
    induction j generalizing v i with
    | zero => simp [walk]
    | succ j ih =>
      rw [walk, step]
      have he (a : ℝ) (k : Color n) : (if i = k then 0 else a) =
          a - (if i = k then a else 0) := by split <;> simp
      simp_rw [ih, he]
      simp [Finset.sum_sub_distrib, degree, pow_succ]
      ring
  have e := expansion J back r (fun _ => 1) x
  simp only [mul_one] at e
  rw [← e, D]
  simp [hc, degree]

end Virial.Certificate.Half
