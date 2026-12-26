import Virial.Green
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The norm bound for tree adjacency

The child lists of different words are disjoint. This lets us estimate
finite sums of squares before constructing the operator on the Hilbert
space. The root has one extra child but is never itself a child.
-/

noncomputable section
open scoped ENNReal

namespace Virial.Spectral

variable {V : Type*} [DecidableEq V] {n : ℕ}

private def nextSet (C : List V → Finset V) (s : Finset (List V)) : Finset (List V) :=
  (s.sigma (α := fun _ => V) C).image fun p => p.2 :: p.1

private lemma sum_nextSet (C : List V → Finset V) (s : Finset (List V))
    (g : List V → ℝ) :
    ∑ k ∈ nextSet C s, g k = ∑ l ∈ s, ∑ x ∈ C l, g (x :: l) := by
  unfold nextSet
  rw [Finset.sum_image, Finset.sum_sigma]
  rintro ⟨l, x⟩ _ ⟨k, y⟩ _ h
  change x :: l = y :: k at h
  obtain ⟨rfl, rfl⟩ := List.cons.inj h
  rfl

private lemma tree_sum_sq (f : TreeSpace V) (s : Finset (List V)) :
    ∑ l ∈ s, ‖f l‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  simpa [Real.rpow_two] using lp.sum_rpow_le_norm_rpow (by norm_num) f s

private lemma child_energy (C : List V → Finset V) (f : TreeSpace V)
    (s : Finset (List V)) :
    ∑ l ∈ s, ∑ x ∈ C l, ‖f (x :: l)‖ ^ 2 ≤ ‖f‖ ^ 2 - ‖f []‖ ^ 2 := by
  have h : [] ∉ nextSet C s := by simp [nextSet]
  have ht := tree_sum_sq f (insert [] (nextSet C s))
  rw [Finset.sum_insert h, sum_nextSet] at ht
  linarith

private lemma parent_energy (C : List V → Finset V)
    (hr : (C []).card = n + 1) (hc : ∀ x l, (C (x :: l)).card ≤ n)
    (f : TreeSpace V) (s : Finset (List V)) :
    ∑ k ∈ s, ‖parentTerm C f k‖ ^ 2 ≤ (n : ℝ) * ‖f‖ ^ 2 + ‖f []‖ ^ 2 := by
  let t := insert [] (s.image List.tail)
  have ht : [] ∈ t := Finset.mem_insert_self _ _
  calc
    _ ≤ ∑ k ∈ s ∪ nextSet C t, ‖parentTerm C f k‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun _ _ _ => sq_nonneg _)
    _ = ∑ k ∈ nextSet C t, ‖parentTerm C f k‖ ^ 2 := by
      refine Finset.sum_union_eq_right ?_
      intro k hk hn
      cases k with
      | nil => simp [parentTerm]
      | cons x l =>
        have hxl : x ∉ C l := by
          intro hx
          apply hn
          exact Finset.mem_image.mpr ⟨⟨l, x⟩, Finset.mem_sigma.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x :: l, hk, rfl⟩), hx⟩, rfl⟩
        simp [parentTerm, hxl]
    _ = ∑ l ∈ t, ((C l).card : ℝ) * ‖f l‖ ^ 2 := by
      rw [sum_nextSet]
      refine Finset.sum_congr rfl fun l _ => ?_
      calc
        _ = ∑ _x ∈ C l, ‖f l‖ ^ 2 := Finset.sum_congr rfl fun x hx => by
          simp [parentTerm, hx]
        _ = _ := by simp
    _ ≤ ∑ l ∈ t, ((n : ℝ) * ‖f l‖ ^ 2 + if l = [] then ‖f []‖ ^ 2 else 0) := by
      refine Finset.sum_le_sum fun l _ => ?_
      cases l with
      | nil =>
        simp only [hr, Nat.cast_add, Nat.cast_one, if_true]
        exact le_of_eq (by ring)
      | cons x l =>
        rw [if_neg (List.cons_ne_nil _ _), add_zero]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc x l)) (sq_nonneg _)
    _ = (n : ℝ) * (∑ l ∈ t, ‖f l‖ ^ 2) + ‖f []‖ ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [ht]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left (tree_sum_sq f t)
      (Nat.cast_nonneg n)) _

private lemma children_cauchy (s : Finset V) (b : V → ℂ) :
    ‖∑ x ∈ s, b x‖ ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, ‖b x‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s b) 2).trans ?_
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun x => ‖b x‖)

private lemma point_energy (hn : 1 ≤ n) (C : List V → Finset V)
    (hr : (C []).card = n + 1) (hc : ∀ x l, (C (x :: l)).card ≤ n)
    (f : TreeSpace V) (l : List V) :
    ‖parentTerm C f l + ∑ x ∈ C l, f (x :: l)‖ ^ 2 ≤
      2 * ‖parentTerm C f l‖ ^ 2 + 2 * (n : ℝ) * ∑ x ∈ C l, ‖f (x :: l)‖ ^ 2 := by
  have hsum : 0 ≤ ∑ x ∈ C l, ‖f (x :: l)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := children_cauchy (C l) (fun x => f (x :: l))
  cases l with
  | nil =>
    simp only [parentTerm, zero_add, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ hsum
    exact_mod_cast (show (C []).card ≤ 2 * n by omega)
  | cons y k =>
    have hd := h.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (hc y k) : ((C (y :: k)).card : ℝ) ≤ n) hsum)
    let a := parentTerm C f (y :: k)
    let b := ∑ x ∈ C (y :: k), f (x :: y :: k)
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans ?_
    linarith only [hd, sq_nonneg (‖a‖ - ‖b‖)]

private lemma path_energy (hn : 1 ≤ n) (C : List V → Finset V)
    (hr : (C []).card = n + 1) (hc : ∀ x l, (C (x :: l)).card ≤ n)
    (f : TreeSpace V) (s : Finset (List V)) :
    ∑ l ∈ s, ‖parentTerm C f l + ∑ x ∈ C l, f (x :: l)‖ ^ 2 ≤
      (2 * Real.sqrt n * ‖f‖) ^ 2 := by
  have h := Finset.sum_le_sum (s := s) fun l _ => point_energy hn C hr hc f l
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  have hroot : ‖f []‖ ^ 2 ≤ (n : ℝ) * ‖f []‖ ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hn)
  have hchild := mul_le_mul_of_nonneg_left (child_energy C f s) (Nat.cast_nonneg n)
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  linarith only [h, hroot, hchild, parent_energy C hr hc f s]

/-- Boundedness on all words, with no finiteness assumption on the alphabet. -/
theorem bounded_path_map (hn : 1 ≤ n) (C : List V → Finset V)
    (hr : (C []).card = n + 1) (hc : ∀ x l, (C (x :: l)).card ≤ n) :
    ∃ A : TreeSpace V →L[ℂ] TreeSpace V, ‖A‖ ≤ 2 * Real.sqrt n ∧
      ∀ f l, A f l = parentTerm C f l + ∑ x ∈ C l, f (x :: l) := by
  let T (f : TreeSpace V) : List V → ℂ := fun l =>
    parentTerm C f l + ∑ x ∈ C l, f (x :: l)
  have hT (f : TreeSpace V) (s : Finset (List V)) :
      ∑ l ∈ s, ‖T f l‖ ^ (2 : ℝ≥0∞).toReal ≤
        (2 * Real.sqrt n * ‖f‖) ^ (2 : ℝ≥0∞).toReal := by
    simpa [T, Real.rpow_two] using path_energy hn C hr hc f s
  let L : TreeSpace V →ₗ[ℂ] TreeSpace V :=
    { toFun := fun f => ⟨T f, memℓp_gen' (E := fun _ : List V => ℂ) (hT f)⟩
      map_add' := by
        intro f g
        apply lp.ext
        funext l
        change T (f + g) l = T f l + T g l
        have hp : parentTerm C (f + g) l = parentTerm C f l + parentTerm C g l := by
          cases l with
          | nil => simp [parentTerm]
          | cons x k => by_cases hx : x ∈ C k <;> simp [parentTerm, hx, lp.coeFn_add]
        simp only [T, hp, lp.coeFn_add, Pi.add_apply, Finset.sum_add_distrib]
        ring
      map_smul' := by
        intro c f
        apply lp.ext
        funext l
        change T (c • f) l = c • T f l
        have hp : parentTerm C (c • f) l = c • parentTerm C f l := by
          cases l with
          | nil => simp [parentTerm]
          | cons x k => by_cases hx : x ∈ C k <;> simp [parentTerm, hx, lp.coeFn_smul]
        simp only [T, hp, lp.coeFn_smul, Pi.smul_apply, smul_add, Finset.smul_sum] }
  have hL (f : TreeSpace V) : ‖L f‖ ≤ 2 * Real.sqrt n * ‖f‖ :=
    lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) (hT f)
  exact ⟨L.mkContinuous _ hL, L.mkContinuous_norm_le (by positivity) hL, fun _ _ => rfl⟩

end Virial.Spectral
