import Virial.RandomConnectedRoutes

/-!
# A second reading with the first path clamped

The clamped kernel fixes each edge used by the first path in both
directions. After the first different bit the new port is unused.
A fresh step can return to the used set, in either direction.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

namespace Route
variable {X : Type} [Fintype X]

def fixed (x : X) : Law X where
  mass y := if x = y then 1 else 0
  nonneg _ := by split <;> simp
  total := by
    have h := hasSum_fintype (fun y : X => if x = y then (1:ℝ) else 0)
    simpa using h

theorem fixed_avg (x : X) (f : X → ℝ) : expectation (fixed x) f = f x := by
  simp [expectation,fixed,ite_mul]

variable (T : X → Bool → X) (D : X → Law X) (A : Finset X) (M : X → X)

def clamp (x : X) : Law X := if x ∈ A then fixed (M x) else D x

def flag (x : X) : ℝ := if x ∈ A then 1 else 0

def Rare (ρ : ℝ) := ∀ x : X, ∀ b : Bool,
  expectation (D x) (fun z => flag A (T z b)) ≤ ρ

def Aligned : X → Plan X → Prop
  | x, [] => x ∈ A
  | x, (z,b)::a => x ∈ A ∧ M x = z ∧ T z (!b) ∉ A ∧ Aligned (T z b) a

theorem pin_step {x z : X} (hx : x ∈ A) (hz : M x = z) (b : Bool)
    (d : ℕ) (f : X → ℝ) :
    read T (clamp D A M) x (d+1) f =
      (read T (clamp D A M) (T z b) d f +
       read T (clamp D A M) (T z (!b)) d f) / 2 := by
  rw [read_step,clamp,if_pos hx,hz,fixed_avg]
  cases b <;> simp [add_comm]

theorem avg_step {P : Law X} {g k e : X → ℝ} {u v : ℝ}
    (h : ∀ z, g z ≤ k z + u + e z * v) (hv : 0 ≤ v)
    {ρ : ℝ} (he : expectation P e ≤ ρ) :
    expectation P g ≤ expectation P k + u + ρ*v := by
  refine le_trans (b := expectation P k + u + expectation P e * v) ?_
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right he hv))
  conv_rhs => rw [← avg_const P u]
  simp only [expectation,sum_mul,← sum_add_distrib,mul_assoc,← mul_add]
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (P.nonneg z)

theorem avg_halves (P : Law X) (u v : X → ℝ) :
    expectation P (fun z => (u z + v z) / 2) = (expectation P u + expectation P v)/2 := by
  simp only [expectation,← sum_add_distrib,sum_div]
  exact sum_congr rfl fun z _ => by ring

variable {T D A M} {ρ H : ℝ} {f : X → ℝ}

theorem after_split (hρ : 0 ≤ ρ) (hr : Rare T D A ρ) (hH : 0 ≤ H)
    (hf : ∀ z, 0 ≤ f z) (hu : ∀ z, f z ≤ H) (d : ℕ) {x : X} (hx : x ∉ A) :
    read T (clamp D A M) x d f ≤ read T D x d f + d*ρ*H := by
  induction d generalizing x with
  | zero => simp [read_zero]
  | succ d ih =>
    let g := fun b z => read T (clamp D A M) (T z b) d f
    let k := fun b z => read T D (T z b) d f
    have h (b : Bool) : expectation (D x) (g b) ≤
        expectation (D x) (k b) + d*ρ*H + ρ*H := by
      refine avg_step (fun z => ?_) hH (hr x b)
      by_cases hz : T z b ∈ A
      · rw [flag,if_pos hz,one_mul]
        have h0 : 0 ≤ k b z := read_nn _ _ _ _ hf
        exact (read_le _ _ _ _ hu).trans (le_add_of_nonneg_left (by positivity))
      · rw [flag,if_neg hz,zero_mul,add_zero]
        exact ih hz
    rw [read_step,read_step T D x,clamp,if_neg hx,avg_halves _ (g false) (g true),
      avg_halves _ (k false) (k true),Nat.cast_add,Nat.cast_one]
    linarith only [h false,h true]

theorem common_prefix (hρ : 0 ≤ ρ) (hr : Rare T D A ρ) (hH : 0 ≤ H)
    (hf : ∀ z, 0 ≤ f z) (hu : ∀ z, f z ≤ H) {a : Plan X} {x : X} (ha : Aligned T A M x a) :
    read T (clamp D A M) x a.length f ≤ follow T D x a f + a.length*ρ*H := by
  induction a generalizing x with
  | nil => simp [read_zero,follow]
  | cons e a ih =>
    obtain ⟨z,b⟩ := e
    rw [Aligned] at ha
    obtain ⟨hx,hz,hb,ht⟩ := ha
    rw [List.length_cons,pin_step T D A M hx hz b,follow,Nat.cast_add,Nat.cast_one]
    linarith only [ih ht,after_split (M := M) hρ hr hH hf hu a.length hb,mul_nonneg hρ hH]

omit [Fintype X] in
theorem flag_nn (A : Finset X) (x : X) : 0 ≤ flag A x := by unfold flag; split <;> norm_num
omit [Fintype X] in
theorem flag_one (A : Finset X) (x : X) : flag A x ≤ 1 := by unfold flag; split <;> norm_num

theorem return_bound (hρ : 0 ≤ ρ) (hr : Rare T D A ρ) (d : ℕ) {x : X} (hx : x ∉ A) :
    read T (clamp D A M) x d (flag A) ≤ d*ρ := by
  induction d generalizing x with
  | zero => simp [read_zero,flag,hx]
  | succ d ih =>
    let g := fun b z => read T (clamp D A M) (T z b) d (flag A)
    have h (b : Bool) : expectation (D x) (g b) ≤ 0 + d*ρ + ρ*1 := by
      rw [← avg_const (D x) 0]
      refine avg_step (fun z => ?_) zero_le_one (hr x b)
      by_cases hz : T z b ∈ A
      · simp only [flag,if_pos hz,one_mul,zero_add]
        exact (read_le _ _ _ _ (flag_one A)).trans (le_add_of_nonneg_left (by positivity))
      · rw [flag,if_neg hz,zero_mul,add_zero,zero_add]
        exact ih hz
    rw [read_step,clamp,if_neg hx,avg_halves _ (g false) (g true),
      Nat.cast_add,Nat.cast_one]
    linarith only [h false,h true]

/-- Either all the bits match or there has been a return to the used set. -/
theorem terminal_bound (hρ : 0 ≤ ρ) (hr : Rare T D A ρ) {a : Plan X} {x : X}
    (ha : Aligned T A M x a) :
    read T (clamp D A M) x a.length (flag A) ≤
      (1/2:ℝ)^a.length + a.length*ρ := by
  induction a generalizing x with
  | nil => simpa [read_zero] using flag_one A x
  | cons e a ih =>
    obtain ⟨z,b⟩ := e
    rw [Aligned] at ha
    obtain ⟨hx,hz,hb,ht⟩ := ha
    rw [List.length_cons,pin_step T D A M hx hz b,Nat.cast_add,Nat.cast_one,pow_succ]
    linarith only [ih ht,return_bound (M := M) hρ hr a.length hb,hρ]

end Route
end Virial.RandomMatching.Connected
