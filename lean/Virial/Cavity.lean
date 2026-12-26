import Virial.Green
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-!
# Comparing a resolvent column with finite deletion ratios

Weighted Cauchy-Schwarz gives a strict contraction of the squared error
after summing over the next layer, at every positive activity.
-/

noncomputable section
namespace Virial.Spectral

variable {V : Type*} {C : List V → Finset V} {t : ℝ} {R : List V → ℝ}
  {m D : ℕ} {a : ℂ} {f : TreeSpace V}

def input (C : List V → Finset V) (a : ℂ) (f : TreeSpace V) (l : List V) :=
  f l + a * ∑ x ∈ C l, f (x :: l)

def error (C : List V → Finset V) (a : ℂ) (f : TreeSpace V) (R : List V → ℝ)
    (l : List V) : ℂ := f l - R l * input C a f l

def loss (C : List V → Finset V) (a : ℂ) (f : TreeSpace V) (R : List V → ℝ)
    (l : List V) : ℝ := ‖error C a f R l‖ ^ 2 / R l

structure Message (C : List V → Finset V) (t : ℝ) (R : List V → ℝ) (m : ℕ) : Prop where
  bounds : ∀ l, 0 < R l ∧ R l ≤ 1
  eqn : ∀ l, l.length ≤ m → R l = (1 + t * ∑ x ∈ C l, R (x :: l))⁻¹

structure Column (C : List V → Finset V) (t : ℝ) (a : ℂ) (f : TreeSpace V) : Prop where
  square : a ^ 2 = -(t : ℂ)
  modulus : ‖a‖ ^ 2 = t
  start : input C a f [] = 1
  step : ∀ l, ∀ x ∈ C l, input C a f (x :: l) = -(a * f l)

lemma Message.balance (h : Message C t R m) (ht : 0 < t) (l : List V) (hl : l.length ≤ m) :
    R l * (1 + t * ∑ x ∈ C l, R (x :: l)) = 1 := by
  have hp := Finset.sum_nonneg (s := C l) fun x _ => (h.bounds (x :: l)).1.le
  rw [h.eqn l hl, inv_mul_cancel₀ (by positivity)]

lemma Message.lower (h : Message C t R m) (ht : 0 < t) (hd : ∀ l, (C l).card ≤ D)
    (l : List V) (hl : l.length ≤ m) : 1 / (1 + t * D) ≤ R l := by
  have hp := Finset.sum_nonneg (s := C l) fun x _ => (h.bounds (x :: l)).1.le
  have hu : ∑ x ∈ C l, R (x :: l) ≤ (D : ℝ) := by
    refine (Finset.sum_le_sum fun x _ => (h.bounds (x :: l)).2).trans ?_
    simpa using (Nat.cast_le (α := ℝ)).mpr (hd l)
  rw [h.eqn l hl, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

lemma Column.transfer (w : Column C t a f) (ht : 0 < t) (h : Message C t R m)
    (l : List V) (hl : l.length ≤ m) :
    error C a f R l = -(R l : ℂ) * a * ∑ x ∈ C l, error C a f R (x :: l) := by
  have he := congrArg Complex.ofReal (h.balance ht l hl)
  push_cast at he
  have hs : ∑ x ∈ C l, error C a f R (x :: l) =
      (∑ x ∈ C l, f (x :: l)) + (∑ x ∈ C l, (R (x :: l) : ℂ)) * (a * f l) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x hx => by rw [error, w.step l x hx, mul_neg, sub_neg_eq_add]
  rw [hs, error, input]
  linear_combination -f l * he +
    (R l : ℂ) * (∑ x ∈ C l, (R (x :: l) : ℂ)) * f l * w.square

lemma Column.propagate (w : Column C t a f) (ht : 0 < t) (hd : ∀ l, (C l).card ≤ D)
    (h : Message C t R m) (l : List V) (hl : l.length ≤ m) :
    loss C a f R l ≤ (1 - 1 / (1 + t * D)) * ∑ x ∈ C l, loss C a f R (x :: l) := by
  have hp := (h.bounds l).1
  have hx (x : V) : 0 ≤ loss C a f R (x :: l) :=
    div_nonneg (sq_nonneg _) (h.bounds _).1.le
  have hcs : ‖∑ x ∈ C l, error C a f R (x :: l)‖ ^ 2 ≤
      (∑ x ∈ C l, R (x :: l)) * ∑ x ∈ C l, loss C a f R (x :: l) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun x _ => (h.bounds _).1.le)
      (fun x _ => hx x) (fun x _ => ?_)
    rw [loss, mul_div_cancel₀ _ (h.bounds _).1.ne']
  calc
    _ = R l * t * ‖∑ x ∈ C l, error C a f R (x :: l)‖ ^ 2 := by
      rw [loss, w.transfer ht h l hl, norm_mul, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hp.le, mul_pow, mul_pow, w.modulus]
      field_simp
    _ ≤ R l * t * ((∑ x ∈ C l, R (x :: l)) * ∑ x ∈ C l, loss C a f R (x :: l)) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun x _ => hx x)
      linarith only [h.balance ht l hl, h.lower ht hd l hl]

end Virial.Spectral
