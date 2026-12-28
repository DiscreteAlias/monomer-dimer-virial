import Virial.RandomSteinSmooth

/-!
# A scalar Poisson Stein solution

Two affine barriers control the lower and upper Poisson tails in units of
the boundary mass. Their slopes change one standard deviation from the mean.
This gives a uniform estimate directly from the mass recurrence.
-/

noncomputable section
open Finset Filter Topology

namespace Virial.RandomMatching.Stein.Scalar
open Smoothing

private def lower (a : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt a + max 0 ((k : ℝ) + 1 + Real.sqrt a - a)

private def upper (a : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt a + max 0 (a + Real.sqrt a - (k : ℝ))

private theorem lower_step {a : ℝ} (ha : 0 < a) (k : ℕ) (hk : (k : ℝ) + 1 ≤ a) :
    a + ((k : ℝ) + 1) * lower a k ≤ a * lower a (k+1) := by
  have hs := Real.sqrt_nonneg a
  rcases le_total ((k : ℝ) + 1 + Real.sqrt a) a with h | h
  · have h₁ : lower a k = Real.sqrt a := by
      rw [lower, max_eq_left (sub_nonpos.mpr h), add_zero]
    have h₂ : Real.sqrt a ≤ lower a (k+1) := le_add_of_nonneg_right (le_max_left _ _)
    rw [h₁]
    exact le_trans (by
      nlinarith only [Real.sq_sqrt ha.le, mul_le_mul_of_nonneg_right h hs])
      (mul_le_mul_of_nonneg_left h₂ ha.le)
  · have h₁ : lower a (k+1) = lower a k + 1 := by
      unfold lower
      rw [Nat.cast_succ, max_eq_right (by linarith : 0 ≤ (k : ℝ) + 1 + 1 + Real.sqrt a - a),
        max_eq_right (sub_nonneg.mpr h)]
      ring
    have h₂ : 0 ≤ lower a k := add_nonneg hs (le_max_left _ _)
    rw [h₁]
    linarith only [mul_le_mul_of_nonneg_right hk h₂]

private theorem upper_step {a : ℝ} (ha : 0 < a) (k : ℕ) (hk : a ≤ (k : ℝ)) :
    a * (1 + upper a (k+1)) ≤ ((k : ℝ) + 1) * upper a k := by
  have hs := Real.sqrt_nonneg a
  rcases le_total (a + Real.sqrt a) ((k : ℝ) + 1) with h | h
  · have h₁ : upper a (k+1) = Real.sqrt a := by
      rw [upper, Nat.cast_succ, max_eq_left (sub_nonpos.mpr h), add_zero]
    have h₂ : Real.sqrt a ≤ upper a k := le_add_of_nonneg_right (le_max_left _ _)
    rw [h₁]
    exact le_trans (by
      nlinarith only [Real.sq_sqrt ha.le, mul_le_mul_of_nonneg_right h hs])
      (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (k : ℝ) + 1 by positivity))
  · have h₁ : 1 + upper a (k+1) = upper a k := by
      unfold upper
      rw [Nat.cast_succ, max_eq_right (sub_nonneg.mpr h),
        max_eq_right (by linarith : 0 ≤ a + Real.sqrt a - (k : ℝ))]
      ring
    have h₂ : 0 ≤ upper a k := add_nonneg hs (le_max_left _ _)
    rw [h₁]
    exact mul_le_mul_of_nonneg_right (by linarith) h₂

private theorem lower_sum {a : ℝ} (ha : 1 ≤ a) (k : ℕ) (hk : (k : ℝ) ≤ a) :
    (∑ j ∈ range (k+1), mass a j) ≤ mass a k * lower a k := by
  have hp : 0 < a := by linarith
  induction k with
  | zero =>
    have hs : 1 ≤ Real.sqrt a := by
      nlinarith only [Real.sqrt_nonneg a, Real.sq_sqrt hp.le, ha]
    rw [sum_range_one]
    exact le_mul_of_one_le_right (mass_nonneg hp.le _)
      (hs.trans (le_add_of_nonneg_right (le_max_left _ _)))
  | succ k ih =>
    rw [Nat.cast_succ] at hk
    rw [sum_range_succ]
    refine (add_le_add (ih (by linarith)) le_rfl).trans ?_
    apply le_of_mul_le_mul_left _ hp
    calc
      _ = mass a (k+1) * (a + ((k : ℝ) + 1) * lower a k) := by
        rw [mul_add, ← mul_assoc a (mass a k), ← mass_step a k]
        ring
      _ ≤ mass a (k+1) * (a * lower a (k+1)) :=
        mul_le_mul_of_nonneg_left (lower_step hp k hk) (mass_nonneg hp.le _)
      _ = _ := by ring

private theorem upper_sum {a : ℝ} (ha : 0 < a) (k : ℕ) (hk : a ≤ (k : ℝ)) :
    1 - (∑ j ∈ range (k+1), mass a j) ≤ mass a k * upper a k := by
  let R (i : ℕ) := (∑ j ∈ range (i+1), mass a j) + mass a i * upper a i
  have hd (i : ℕ) (hi : k ≤ i) : R (i+1) ≤ R i := by
    have hs := upper_step ha i (hk.trans (Nat.cast_le.mpr hi))
    have ht : mass a (i+1) * (1 + upper a (i+1)) ≤ mass a i * upper a i := by
      apply le_of_mul_le_mul_left _ ha
      calc
        _ = mass a (i+1) * (a * (1 + upper a (i+1))) := by ring
        _ ≤ mass a (i+1) * (((i : ℝ) + 1) * upper a i) :=
          mul_le_mul_of_nonneg_left hs (mass_nonneg ha.le _)
        _ = _ := by rw [← mul_assoc a (mass a i), ← mass_step a i]; ring
    unfold R
    rw [sum_range_succ (mass a) (i+1)]
    linarith only [ht]
  have hsub (d : ℕ) : R (k+d) ≤ R k := by
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact (hd (k+d) (by omega)).trans ih
  have ht : 1 ≤ R k := by
    apply le_of_tendsto (mass_total a).tendsto_sum_nat
    filter_upwards [eventually_ge_atTop (k+1)] with i hi
    obtain ⟨d,hd'⟩ := Nat.exists_eq_add_of_le hi
    rw [show i = k+d+1 by omega]
    have hu : 0 ≤ upper a (k+d) := add_nonneg (Real.sqrt_nonneg _) (le_max_left _ _)
    exact (le_add_of_nonneg_right (mul_nonneg (mass_nonneg ha.le _) hu)).trans (hsub d)
  unfold R at ht
  linarith only [ht]

/-- Solution with the value at zero fixed to zero. -/
def solve (a : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => (∑ j ∈ range (k+1), mass a j * (g j - avg (mass a) g)) / (a * mass a k)

private theorem mass_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < mass a k := by
  unfold mass
  positivity

theorem solve_eq {a : ℝ} (ha : 0 < a) (g : ℕ → ℝ) (k : ℕ) :
    a * solve a g (k+1) - (k : ℝ) * solve a g k = g k - avg (mass a) g := by
  have hs (j : ℕ) : a * mass a j * solve a g (j+1) =
      ∑ i ∈ range (j+1), mass a i * (g i - avg (mass a) g) := by
    rw [solve, mul_div_cancel₀ _ (mul_pos ha (mass_pos ha j)).ne']
  apply mul_left_cancel₀ (mass_pos ha k).ne'
  have hz : mass a k * (k : ℝ) * solve a g k =
      ∑ i ∈ range k, mass a i * (g i - avg (mass a) g) := by
    cases k with
    | zero => simp
    | succ j => rw [Nat.cast_succ, mul_comm (mass a (j+1)), mass_step, hs]
  rw [mul_sub, ← mul_assoc, mul_comm (mass a k) a, hs,
    ← mul_assoc (mass a k), hz, sum_range_succ]
  ring

private theorem center_bound {a : ℝ} (ha : 0 < a) {g : ℕ → ℝ} (hg : ∀ j, |g j| ≤ 1)
    (m : ℕ) :
    |∑ j ∈ range m, mass a j * (g j - avg (mass a) g)| ≤
      2 * min (∑ j ∈ range m, mass a j) (1 - ∑ j ∈ range m, mass a j) := by
  let f (j : ℕ) := mass a j * (g j - avg (mass a) g)
  have hb (j : ℕ) : |f j| ≤ 2 * mass a j := by
    unfold f
    rw [abs_mul, abs_of_nonneg (mass_nonneg ha.le _), mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ (mass_nonneg ha.le _)
    exact (abs_sub _ _).trans ((add_le_add (hg j)
      (avg_bound (mass_nonneg ha.le) (mass_total a) hg)).trans_eq (by norm_num))
  have ht : HasSum f 0 := by
    have hs : Summable (fun j => mass a j * g j) := by
      apply Summable.of_norm
      refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) ?_ (mass_total a).summable
      intro j
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mass_nonneg ha.le _)]
      exact mul_le_of_le_one_right (mass_nonneg ha.le _) (hg j)
    have he : HasSum (fun j => mass a j * g j) (avg (mass a) g) := hs.hasSum
    simpa only [f, mul_sub, one_mul, sub_self] using
      he.sub ((mass_total a).mul_right (avg (mass a) g))
  have hle (v : ℕ → ℝ) (hv : HasSum v 0) (hp : ∀ j, |v j| ≤ 2 * mass a j) :
      (∑ j ∈ range m, v j) ≤ 2 * (1 - ∑ j ∈ range m, mass a j) := by
    have h : HasSum (fun j => 2 * mass a j + v j) 2 := by
      simpa only [mul_one, add_zero] using ((mass_total a).mul_left 2).add hv
    have hh := h.summable.sum_le_tsum (range m)
      (fun j _ => show 0 ≤ 2 * mass a j + v j by linarith only [(abs_le.mp (hp j)).1])
    rw [h.tsum_eq, sum_add_distrib, ← mul_sum] at hh
    linarith only [hh]
  change |∑ j ∈ range m, f j| ≤ _
  rcases le_total (∑ j ∈ range m, mass a j) (1 - ∑ j ∈ range m, mass a j) with hh | hh
  · rw [min_eq_left hh, mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hb j)
  · rw [min_eq_right hh]
    have hn := hle (fun j => -f j) (by simpa only [neg_zero] using ht.neg)
      (fun j => by rw [abs_neg]; exact hb j)
    rw [sum_neg_distrib] at hn
    exact abs_le.mpr ⟨by linarith only [hn], hle f ht hb⟩

/-- A uniform bound for every bounded scalar test at mean at least one. -/
theorem solve_bound {a : ℝ} (ha : 1 ≤ a) {g : ℕ → ℝ} (hg : ∀ j, |g j| ≤ 1)
    (k : ℕ) : |solve a g k| ≤ 6 / Real.sqrt a := by
  have hp : 0 < a := by linarith
  have hs : 1 ≤ Real.sqrt a := by
    nlinarith only [Real.sqrt_nonneg a, Real.sq_sqrt hp.le, ha]
  cases k with
  | zero => rw [solve, abs_zero]; positivity
  | succ k =>
    have hm := mass_pos hp k
    have ht : min (∑ j ∈ range (k+1), mass a j) (1 - ∑ j ∈ range (k+1), mass a j)
        ≤ mass a k * (3 * Real.sqrt a) := by
      rcases le_total (k : ℝ) a with h | h
      · refine (min_le_left _ _).trans ((lower_sum ha k h).trans ?_)
        apply mul_le_mul_of_nonneg_left _ hm.le
        unfold lower
        rw [add_max]
        exact max_le (by linarith) (by linarith)
      · refine (min_le_right _ _).trans ((upper_sum hp k h).trans ?_)
        apply mul_le_mul_of_nonneg_left _ hm.le
        unfold upper
        rw [add_max]
        exact max_le (by linarith) (by linarith)
    rw [solve, abs_div, abs_of_pos (mul_pos hp hm)]
    apply (div_le_div_iff₀ (mul_pos hp hm) (Real.sqrt_pos.mpr hp)).mpr
    calc
      _ ≤ (2 * (mass a k * (3 * Real.sqrt a))) * Real.sqrt a :=
        mul_le_mul_of_nonneg_right ((center_bound hp hg (k+1)).trans
          (mul_le_mul_of_nonneg_left ht (by norm_num))) (Real.sqrt_nonneg a)
      _ = _ := by
        rw [show 2 * (mass a k * (3 * Real.sqrt a)) * Real.sqrt a =
          6 * (Real.sqrt a ^ 2 * mass a k) by ring, Real.sq_sqrt hp.le]

end Virial.RandomMatching.Stein.Scalar
