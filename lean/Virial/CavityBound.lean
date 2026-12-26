import Virial.Cavity
import Virial.PathOperatorBound

/-!
# Uniform convergence of root vacancies

An arbitrary finite frontier carries bounded total error, by square
summability of the resolvent column. The contraction at each additional
level then gives a quantitative estimate independent of boundary data.
-/

noncomputable section
namespace Virial.Spectral

variable {V : Type*} {C : List V → Finset V} {t : ℝ} {R : List V → ℝ}
  {m D : ℕ} {a : ℂ} {f : TreeSpace V}

private lemma local_loss (w : Column C t a f) (ht : 0 < t) (hd : ∀ l, (C l).card ≤ D)
    (h : Message C t R m) (l : List V) (hl : l.length ≤ m) :
    loss C a f R l ≤ (1 + t * D) *
      (2 * ‖f l‖ ^ 2 + 2 * t * D * ∑ x ∈ C l, ‖f (x :: l)‖ ^ 2) := by
  have hp := (h.bounds l).1
  have hu := (h.bounds l).2
  let b := ∑ x ∈ C l, f (x :: l)
  have h1 : ‖error C a f R l‖ ≤ ‖f l‖ + ‖a‖ * ‖b‖ := by
    have e : error C a f R l = ((1 - R l : ℝ) : ℂ) * f l - (R l : ℂ) * (a * b) := by
      simp only [error, input, b, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [e]
    apply (norm_sub_le _ _).trans
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hp.le, Real.norm_of_nonneg (sub_nonneg.mpr hu)]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (by linarith))
      (mul_le_of_le_one_left (by positivity) hu)
  have hb : ‖b‖ ^ 2 ≤ (D : ℝ) * ∑ x ∈ C l, ‖f (x :: l)‖ ^ 2 :=
    (children_cauchy (C l) fun x => f (x :: l)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd l))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hr : (R l)⁻¹ ≤ 1 + t * D := by
    rw [h.eqn l hl, inv_inv]
    have hu' : ∑ x ∈ C l, R (x :: l) ≤ (D : ℝ) := by
      refine (Finset.sum_le_sum fun x _ => (h.bounds (x :: l)).2).trans ?_
      simpa using (Nat.cast_le (α := ℝ)).mpr (hd l)
    gcongr
  rw [loss, div_eq_mul_inv, mul_comm]
  refine mul_le_mul hr ?_ (sq_nonneg _) (by positivity)
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  have he : (‖a‖ * ‖b‖) ^ 2 ≤ t * (D * ∑ x ∈ C l, ‖f (x :: l)‖ ^ 2) := by
    rw [mul_pow, w.modulus]
    exact mul_le_mul_of_nonneg_left hb ht.le
  linarith only [he, sq_nonneg (‖f l‖ - ‖a‖ * ‖b‖)]

def rate (t : ℝ) (D : ℕ) := 1 - 1 / (1 + t * D)

theorem rate_bounds (ht : 0 < t) (D : ℕ) : 0 ≤ rate t D ∧ rate t D < 1 := by
  unfold rate
  have h : 0 < 1 + t * D := by positivity
  exact ⟨sub_nonneg.mpr ((div_le_one h).mpr (by have := mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) D); linarith)),
    sub_lt_self _ (by positivity)⟩

variable [DecidableEq V]

omit [DecidableEq V] in
def energy (t : ℝ) (D : ℕ) (f : TreeSpace V) :=
  (1 + t * D) * (2 * ‖f‖ ^ 2 + 2 * t * D * ‖f‖ ^ 2)

private lemma frontier (w : Column C t a f) (ht : 0 < t) (hd : ∀ l, (C l).card ≤ D)
    (h : Message C t R m) (k : ℕ) (s : Finset (List V))
    (hs : ∀ l ∈ s, l.length + k ≤ m) :
    ∑ l ∈ s, loss C a f R l ≤ rate t D ^ k * energy t D f := by
  induction k generalizing s with
  | zero =>
    rw [pow_zero, one_mul]
    apply (Finset.sum_le_sum (fun l hl => local_loss w ht hd h l (hs l hl))).trans
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    unfold energy
    have hc := (child_energy C f s).trans (sub_le_self _ (sq_nonneg _))
    have hf := tree_sum_sq f s
    gcongr
  | succ k ih =>
    apply (Finset.sum_le_sum (fun l hl => w.propagate ht hd h l
      (by have := hs l hl; omega))).trans
    rw [← Finset.mul_sum, ← sum_nextSet, pow_succ', mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (rate_bounds ht D).1
    apply ih
    intro l hl
    obtain ⟨⟨u,x⟩,hu,rfl⟩ := Finset.mem_image.mp hl
    have hv := hs u (Finset.mem_sigma.mp hu).1
    change (x :: u).length + k ≤ m
    rw [List.length_cons]
    omega

theorem Column.root_bound (w : Column C t a f) (ht : 0 < t) (hd : ∀ l, (C l).card ≤ D)
    (h : Message C t R m) :
    ‖f [] - (R [] : ℂ)‖ ^ 2 ≤ rate t D ^ m * energy t D f := by
  have H := frontier w ht hd h m {[]} (by simp)
  rw [Finset.sum_singleton, loss, error, w.start, mul_one] at H
  exact (le_div_self (sq_nonneg _) (h.bounds []).1 (h.bounds []).2).trans H

end Virial.Spectral
