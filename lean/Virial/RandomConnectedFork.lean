import Virial.RandomConnectedPlant

/-!
# A cubic replacement tree, read by two independent routes

The next pair of children has an arbitrary joint law depending on the
current state. Shared draws are charged once. Once two routes separate,
their continuation means multiply. States can carry the side and class.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

variable {n r m : ℕ} {P : Law (Pairing n r)} {A : ℝ}


namespace Fork
variable {X I : Type} [Fintype X] [Fintype I]

/-- Conditional mean of the terminal payoff of one uniform route. -/
def walk (K : X → Law (X × X)) (f : X → ℝ) : ℕ → X → ℝ
  | 0, x => f x
  | l+1, x => expectation (K x) fun y =>
      (walk K f l y.1 + walk K f l y.2) / 2

/-- Two route readings with a common tree. The first and second terms
correspond to equal choices of child. The other choices split. -/
def pair (K : X → Law (X × X)) (f g : X → ℝ) : ℕ → X → ℝ
  | 0, x => f x * g x
  | l+1, x => expectation (K x) fun y =>
      (pair K f g l y.1 + pair K f g l y.2 +
       walk K f l y.1 * walk K g l y.2 +
       walk K f l y.2 * walk K g l y.1) / 4

variable {K : X → Law (X × X)} {f g : X → ℝ} {t M D : ℝ} {l : ℕ}

def Mixed (K : X → Law (X × X)) (f : X → ℝ) (t M : ℝ) (l : ℕ) :=
  ∀ i ≤ l, ∀ x, |walk K f i x| ≤ M * t^i

theorem pair_bound (ht : 0 ≤ t) (hD : M^2 ≤ D) (hg : D + M^2 ≤ 2 * D * t^2)
    (hf : Mixed K f t M l) (hh : Mixed K g t M l) (x : X) :
    |pair K f g l x| ≤ D * t^(2*l) := by
  have hmul (i) (hi : i ≤ l) (u v : X) :
      |walk K f i u * walk K g i v| ≤ M^2 * t^(2*i) := by
    rw [abs_mul]
    refine (mul_le_mul (hf i hi u) (hh i hi v) (abs_nonneg _)
      ((abs_nonneg _).trans (hf i hi u))).trans_eq ?_
    rw [← sq, mul_pow, ← pow_mul, Nat.mul_comm i 2]
  revert hmul
  induction l generalizing x with
  | zero =>
    intro hmul
    simpa [pair,walk] using (hmul 0 le_rfl x x).trans
      (mul_le_mul_of_nonneg_right hD (by positivity))
  | succ l ih =>
    intro hmul
    have h1 (i) (hi : i ≤ l) := hf i (Nat.le_succ_of_le hi)
    have h2 (i) (hi : i ≤ l) := hh i (Nat.le_succ_of_le hi)
    have h3 (i) (hi : i ≤ l) := hmul i (Nat.le_succ_of_le hi)
    have h4 (y : X) : |pair K f g l y| ≤ D * t^(2*l) := by
      apply ih <;> first | exact h1 | exact h2 | exact h3
    rw [pair,expectation]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have he : D*t^(2*(l+1)) = ∑ y, (K x).mass y * (D*t^(2*(l+1))) := by
      rw [← sum_mul,Lift.total,one_mul]
    conv_rhs => rw [he]
    refine sum_le_sum fun y _ => ?_
    rw [abs_mul,abs_of_nonneg ((K x).nonneg y)]
    apply mul_le_mul_of_nonneg_left _ ((K x).nonneg y)
    dsimp only
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4), div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (h3 l le_rfl y.2 y.1)).trans ?_)
    refine (add_le_add (add_le_add (abs_add_le _ _) (h3 l le_rfl y.1 y.2)) le_rfl).trans ?_
    refine (add_le_add (add_le_add (add_le_add (h4 y.1) (h4 y.2)) le_rfl) le_rfl).trans ?_
    rw [show 2*(l+1) = 2*l+2 by omega,pow_add]
    linarith only [mul_le_mul_of_nonneg_right hg (show 0 ≤ t^(2*l) by positivity)]

/-- The stationary margins are removed before joining the two arms. -/
def energy (K : X → Law (X × X)) (f : I → X → ℝ) (w : I → ℝ)
    (x y : X) (u v : ℕ) :=
  ∑ i, ∑ j, w i * w j * pair K (f i) (f j) u x * pair K (f i) (f j) v y

theorem energy_bound (ht : 0 ≤ t) (hD : M^2 ≤ D) (hg : D + M^2 ≤ 2 * D * t^2)
    {f : I → X → ℝ} {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, Mixed K (f i) t M l) (x y : X) {u v : ℕ} (hu : u ≤ l) (hv : v ≤ l) :
    |energy K f w x y u v| ≤ (∑ i, w i)^2 * D^2 * t^(2*(u+v)) := by
  have h' (i : I) (z : ℕ) (hz : z ≤ l) : Mixed K (f i) t M z :=
    fun a ha => hf i a (ha.trans hz)
  have he : (∑ i, w i)^2 * D^2 * t^(2*(u+v)) =
      ∑ i, ∑ j, w i * w j * D^2 * t^(2*(u+v)) := by
    rw [sq]
    simp only [← sum_mul,← mul_sum]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
  rw [abs_mul,abs_mul,abs_of_nonneg (mul_nonneg (hw i) (hw j))]
  have h₁ := pair_bound ht hD hg (h' i u hu) (h' j u hu) x
  have h₂ := pair_bound ht hD hg (h' i v hv) (h' j v hv) y
  have h₃ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (hw i) (hw j))
  refine (mul_le_mul h₃ h₂ (abs_nonneg _) ((mul_nonneg (mul_nonneg (hw i) (hw j))
    (abs_nonneg _)).trans h₃)).trans_eq ?_
  rw [Nat.mul_add,pow_add]
  ring

end Fork

end Virial.RandomMatching.Connected
