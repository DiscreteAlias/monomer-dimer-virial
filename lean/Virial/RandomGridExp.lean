import Virial.RandomGridDefect

/-! Quantitative exponential comparison through a moving degree cutoff. -/

noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching

def seriesPow (A : ℕ → ℝ) (l j : ℕ) : ℝ :=
  PowerSeries.coeff j ((PowerSeries.mk A)^l)

def seriesExp (A : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ l ∈ range (j+1), seriesPow A l j / (l.factorial : ℝ)

theorem seriesPow_succ (A : ℕ → ℝ) (l : ℕ) :
    seriesPow A (l+1) = truncConv (seriesPow A l) A := by
  funext j
  rw [seriesPow, pow_succ, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [truncConv, seriesPow, PowerSeries.coeff_mk]

theorem seriesPow_one (A : ℕ → ℝ) : seriesPow A 1 = A := by
  funext j
  simp [seriesPow]

theorem seriesExp_hasSum {A : ℕ → ℝ} (ha : A 0 = 0) (j : ℕ) :
    HasSum (fun l : ℕ => seriesPow A l j / (l.factorial : ℝ)) (seriesExp A j) := by
  refine hasSum_sum_of_ne_finset_zero (s := range (j+1)) ?_
  intro l hl
  obtain ⟨D,hD⟩ := PowerSeries.X_dvd_iff.mpr
    (by rw [PowerSeries.constantCoeff_mk,ha] : PowerSeries.constantCoeff (PowerSeries.mk A) = 0)
  rw [seriesPow, hD, mul_pow, PowerSeries.coeff_X_pow_mul',
    if_neg (by rw [mem_range] at hl; omega), zero_div]

theorem truncMass_conv_sub (m : ℕ) (A B D : ℕ → ℝ) :
    truncMass m (fun j => truncConv A D j - truncConv B D j) ≤
      truncMass m (fun j => A j - B j) * truncMass m D := by
  simpa only [truncConv, sub_mul, sum_sub_distrib] using
    truncMass_conv m (fun j => A j - B j) D

variable {n m : ℕ}

theorem grid_pow_contraction (hm : m ≤ n) (f : ℕ → ℝ) (l : ℕ) :
    truncMass m (coeff n (fun i => (f i)^(l+1))) ≤ truncMass m (coeff n f)^(l+1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    simp only [pow_succ _ (l+1)]
    exact (grid_mul_contraction hm (fun i => (f i)^(l+1)) f).trans
      (mul_le_mul_of_nonneg_right ih (truncMass_nonneg _ _))

theorem grid_pow_defect (hn : 0 < n) (hm : m ≤ n) (f : ℕ → ℝ) (l : ℕ) :
    truncMass m (fun j => coeff n (fun i => (f i)^(l+1)) j -
        seriesPow (coeff n f) (l+1) j) ≤
      (2 * (m:ℝ)^2 / n) * l * truncMass m (coeff n f)^(l+1) := by
  induction l with
  | zero => simp [seriesPow_one, truncMass]
  | succ l ih =>
    let X := truncMass m (coeff n f)
    let D := 2 * (m:ℝ)^2 / n
    have hx : 0 ≤ X := truncMass_nonneg _ _
    have hd : 0 ≤ D := by unfold D; positivity
    let g := fun i => (f i)^(l+1)
    rw [seriesPow_succ (coeff n f) (l+1)]
    simp only [pow_succ _ (l+1)]
    refine (truncMass_triangle m (coeff n (fun i => g i * f i))
      (truncConv (coeff n g) (coeff n f)) _).trans ?_
    calc
      _ ≤ D * X^(l+1) * X + D * l * X^(l+1) * X := by
        apply add_le_add
        · refine (grid_mul_defect hn hm g f).trans ?_
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (grid_pow_contraction hm f l) hd) hx
        · exact (truncMass_conv_sub m _ _ _).trans (mul_le_mul_of_nonneg_right ih hx)
      _ = _ := by change _ = D * (↑(l+1) : ℝ) * (X^(l+1) * X); push_cast; ring

theorem coeff_hasSum {u : ℕ → ℕ → ℝ} {f : ℕ → ℝ}
    (h : ∀ i, HasSum (fun l => u l i) (f i)) (n j : ℕ) :
    HasSum (fun l => coeff n (u l) j) (coeff n f j) := by
  have hd (k i : ℕ) : HasSum (fun l => diff k (u l) i) (diff k f i) := by
    induction k generalizing i with
    | zero => exact h i
    | succ k ih => exact (ih (i+1)).sub (ih i)
  exact (hd j 0).mul_left _

theorem truncMass_series {U : ℕ → ℕ → ℝ} {V : ℕ → ℝ} {v : ℕ → ℝ} {a : ℝ}
    (hu : ∀ j : ℕ, j ≤ m → HasSum (fun l => U l j) (V j))
    (hv : HasSum v a) (hh : ∀ l, truncMass m (U l) ≤ v l) : truncMass m V ≤ a := by
  have ht : Tendsto (fun L => truncMass m (fun j => ∑ l ∈ range L, U l j))
      atTop (𝓝 (truncMass m V)) :=
    tendsto_finset_sum _ fun j hj => (hu j (mem_range_succ_iff.mp hj)).tendsto_sum_nat.abs
  exact le_of_tendsto_of_tendsto' ht hv.tendsto_sum_nat fun L =>
    (truncMass_sum (range L) m U).trans (sum_le_sum fun l _ => hh l)

private theorem real_exp_sum (x : ℝ) :
    HasSum (fun l : ℕ => x^l / (l.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

theorem coeff_exp_hasSum (n : ℕ) (f : ℕ → ℝ) (j : ℕ) :
    HasSum (fun l : ℕ => coeff n (fun i => (f i)^l) j / (l.factorial : ℝ))
      (coeff n (fun i => Real.exp (f i)) j) := by
  have h := coeff_hasSum (u := fun l i => (f i)^l / (l.factorial : ℝ))
    (f := fun i => Real.exp (f i)) (fun i => real_exp_sum _) n j
  convert h using 1
  funext l
  simp only [div_eq_inv_mul, coeff, diff_mul]
  ring

/-- The grid exponential is compared directly to an ordinary Taylor exponential.
There is no factor exponential in the truncation order. -/
theorem grid_exp_defect (hn : 0 < n) (hm : m ≤ n) (f : ℕ → ℝ) (hf : f 0 = 0) :
    truncMass m (fun j => coeff n (fun i => Real.exp (f i)) j - seriesExp (coeff n f) j) ≤
      2 * (m:ℝ)^2 / n * Real.exp (2 * truncMass m (coeff n f)) := by
  let D := 2 * (m:ℝ)^2 / n
  let X := truncMass m (coeff n f)
  let U := fun l j => coeff n (fun i => (f i)^l) j - seriesPow (coeff n f) l j
  have hx : 0 ≤ X := truncMass_nonneg _ _
  have hd : 0 ≤ D := by unfold D; positivity
  have ha : coeff n f 0 = 0 := by simp [coeff, diff, hf]
  refine truncMass_series (U := fun l j => U l j / (l.factorial : ℝ)) ?_
    ((real_exp_sum (2*X)).mul_left D) ?_
  · intro j _
    simpa only [U, sub_div] using (coeff_exp_hasSum n f j).sub (seriesExp_hasSum ha j)
  intro l
  have hb : truncMass m (U l) ≤ D * (2*X)^l := by
    cases l with
    | zero =>
      have h₀ (j : ℕ) : U 0 j = 0 := by
        have h := diff_choose_at_zero 0 j
        simp only [Nat.choose_zero_right,Nat.cast_one] at h
        simp only [U, pow_zero, coeff, h, seriesPow, PowerSeries.coeff_one]
        by_cases hj : j = 0
        · subst j; simp
        · simp [hj, Ne.symm hj]
      simp only [truncMass, h₀, abs_zero, sum_const_zero]
      positivity
    | succ l =>
      have hl : (l:ℝ) ≤ 2^(l+1) := by
        have hp : l+1 < 2^(l+1) := Nat.lt_two_pow_self
        exact_mod_cast (Nat.le_succ l).trans hp.le
      rw [mul_pow, ← mul_assoc]
      exact (grid_pow_defect hn hm f l).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hl hd) (pow_nonneg hx _))
  have hp : 0 < (l.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  simp only [div_eq_inv_mul, truncMass_scale, abs_of_pos (inv_pos.mpr hp)]
  exact (mul_le_mul_of_nonneg_left hb (inv_pos.mpr hp).le).trans_eq (by ring)

end Virial.RandomMatching
