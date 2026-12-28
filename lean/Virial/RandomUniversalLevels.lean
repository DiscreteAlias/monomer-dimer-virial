import Virial.RandomUniversalRate

/-!
# Subcritical estimates on an initial segment of the grid

The projection onto the first n/d levels is evaluated on the full grid.
Its shape and its moment bounds have a summable product whenever the
denominator d satisfies the window criterion.
-/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.SmallLevels

variable {q d n j : ℕ} {S : ℝ}

theorem pairing_decay (hq : 2 ≤ q) (hd : 0 < d) (hj : 1 ≤ j) (hu : j ≤ n / d) :
    (∑ p : Pairing n (q+1), (coord n q (pairRatio p) j)^2) ≤
      (Fintype.card (Pairing n (q+1)):ℝ) *
        (2 * Real.exp 2 * ((j:ℝ)+1) * amplitudeBase q d ^ j)^2 := by
  have hjn := hu.trans (Nat.div_le_self n d)
  have hq' : 2 ≤ (q:ℝ) := by exact_mod_cast hq
  have hp := amplitudeBase_pos hq' d
  have he := exp_phi_bound hq' hd (by omega) hu
  have ha := amplitude_nat_le_of_exp hq hj hjn he
    (shiftedSum_le_amplitudeEval hq hj hjn)
  rw [pairing_coord_second hq hj hjn]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 2) (by positivity)
  · have := shiftedSum_nonneg hq hj hjn
    positivity
  · refine ha.trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    nlinarith [Real.sq_sqrt (by positivity : (0:ℝ) ≤ j), sq_nonneg (Real.sqrt j - 1)]

theorem projected_squares (hq : 2 ≤ q) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ j, j ≤ n / d →
      ∑ A ∈ graphs n (q+1), (coord n q (normalized (q+1) A) j)^2 ≤
      (graphs n (q+1)).card * (C * ((j:ℝ)+1) * amplitudeBase q d ^ j)^2 := by
  obtain ⟨c,hc,hs⟩ := simplicity_floor (show 0 < q+1 by omega)
  let K := 2 * Real.exp 2
  have hk : 0 < K := by unfold K; positivity
  refine ⟨1 + K / Real.sqrt c, by positivity, ?_⟩
  filter_upwards [hs] with n hs
  intro j hj
  have hk' : 0 < K / Real.sqrt c := by positivity
  by_cases hz : j = 0
  · subst j
    have hzero (A : Adj n) : coord n q (normalized (q+1) A) 0 = 1 := by
      simpa only [Nat.add_sub_cancel] using normalized_coord_zero (r := q+1) A
    simp only [hzero, one_pow, sum_const, nsmul_eq_mul, mul_one,
      Nat.cast_zero, zero_add, pow_zero]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith : 1 ≤ 1 + K / Real.sqrt c))
  let x := ((j:ℝ)+1) * amplitudeBase q d ^ j
  have hb := mean_transfer hc hs (fun A => (coord n q (normalized (q+1) A) j)^2)
    (fun p => (coord n q (pairRatio p) j)^2)
    (fun _ hp => congrArg (fun f : ℕ → ℝ => (coord n q f j)^2)
      (funext (pairRatio_simple hp)).symm)
    (fun _ => sq_nonneg _) (sq_nonneg _) (pairing_decay hq hd (by omega) hj)
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  change (K * ((j:ℝ)+1) * amplitudeBase q d ^ j)^2 / c ≤
    ((1 + K / Real.sqrt c) * ((j:ℝ)+1) * amplitudeBase q d ^ j)^2
  rw [mul_assoc K, mul_assoc (1 + K / Real.sqrt c)]
  change (K * x)^2 / c ≤ ((1 + K / Real.sqrt c) * x)^2
  have he : (K * x)^2 / c = (K / Real.sqrt c)^2 * x^2 := by
    rw [div_pow, Real.sq_sqrt hc.le, mul_pow, div_mul_eq_mul_div]
  rw [he, mul_pow (1 + K / Real.sqrt c) x]
  exact mul_le_mul_of_nonneg_right
    (by nlinarith : (K / Real.sqrt c)^2 ≤ (1 + K / Real.sqrt c)^2) (sq_nonneg x)

theorem wt_level_initial (h : Window q S d) (hn : 0 < n) (hj : j ≤ n / d) :
    wt n S (level n j q) ≤ columnBase q S d ^ j := by
  let Q := lowerDegree q d
  let f (l i : ℕ) :=
    (1 - (n : ℝ) / (((q:ℝ) + 1) * n - l)) / (1 - (i : ℝ) / (((q:ℝ) + 1) * n - l))
  have hQ : 2 ≤ Q := h.lower
  have hS := h.weight
  have hC : 0 ≤ (Q - 1) / (Q - S) := div_nonneg (by linarith) (sub_nonneg.mpr h.gap.le)
  have hf : ∀ l, l < j → wt n S (f l) ≤ (Q - 1) / (Q - S) := by
    intro l hl
    have hle : l ≤ n / d := hl.le.trans hj
    have hl' : (l:ℝ) * d ≤ n := by exact_mod_cast (Nat.le_div_iff_mul_le h.pos).mp hle
    have hd : (0:ℝ) < d := by exact_mod_cast h.pos
    have hld : (l:ℝ) ≤ 1/(d:ℝ) * n := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hd]
      exact hl'
    exact wt_level_factor (D := ((q:ℝ) + 1) * n - l) hn hQ hS h.gap
      (by unfold Q lowerDegree; rw [sub_mul]; linarith)
  change wt n S (fun i => B n j i * ∏ l ∈ range j, f l i) ≤ _
  calc
    _ ≤ wt n S (B n j) * wt n S (fun i => ∏ l ∈ range j, f l i) :=
      wt_mul_le n hS (B n j) (fun i => ∏ l ∈ range j, f l i)
    _ ≤ S^j * ((Q - 1) / (Q - S))^j := by
      rw [wt_B (hj.trans (Nat.div_le_self n d))]
      exact mul_le_mul_of_nonneg_left (wt_prod_range_le hS hC f hf)
        (pow_nonneg (zero_le_one.trans hS) _)
    _ = _ := by
      change _ = (S * (Q - 1) / (Q - S))^j
      rw [← mul_pow, mul_div_assoc]

def projection (q d : ℕ) (A : Adj n) (i : ℕ) : ℝ :=
  ∑ j ∈ range (n / d + 1), coord n q (normalized (q+1) A) j * level n j q i

theorem projection_eq (hq : 2 ≤ q) (A : Adj n) {i : ℕ} (hi : i ≤ n / d) :
    projection q d A i = normalized (q+1) A i := by
  have he := level_expansion (hi.trans (Nat.div_le_self n d)) hq (normalized (q+1) A)
  refine Eq.trans ?_ he.symm
  refine sum_subset (range_mono (Nat.succ_le_succ (Nat.div_le_self n d))) ?_
  intro j _ hj
  rw [mem_range] at hj
  rw [level_zero_of_lt (by omega : i < j), mul_zero]

private theorem wt_sum {R : ℝ} (hR : 0 ≤ R) (m : ℕ)
    (a : ℕ → ℝ) (V : ℕ → ℕ → ℝ) :
    wt n R (fun i => ∑ j ∈ range m, a j * V j i) ≤
      ∑ j ∈ range m, |a j| * wt n R (V j) := by
  induction m with
  | zero => simp [wt_const_eq]
  | succ m ih =>
    simp only [sum_range_succ]
    refine (wt_add_le n hR _ _).trans (add_le_add ih ?_)
    exact (wt_const_mul n R (a m) (V m)).le

theorem projection_tight (h : Window q S d) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop,
      1-δ < fraction n (q+1) (fun A => wt n S (projection q d A) ≤ M) := by
  have hq : 2 ≤ q := by exact_mod_cast h.degree
  let a := amplitudeBase q d
  let b := columnBase q S d
  have ha : 0 < a := amplitudeBase_pos h.degree d
  have hb : 0 < b := h.column_pos
  obtain ⟨C,hC,hm⟩ := projected_squares hq h.pos
  let D := fun j : ℕ => C * ((j:ℝ)+1) * a^j
  let c := fun j : ℕ => D j * b^j
  have hd (j : ℕ) : 0 < D j := by unfold D; positivity
  have hc (j : ℕ) : 0 ≤ c j := mul_nonneg (hd j).le (pow_nonneg hb.le _)
  have hsum : Summable c := by
    have h' : ‖a*b‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha.le hb.le)]
      exact h.decay
    have hser := ((summable_pow_mul_geometric_of_norm_lt_one 1 h').add
      (summable_geometric_of_norm_lt_one h')).mul_left C
    refine hser.congr (fun j => ?_)
    simp only [c,D,pow_one,mul_pow]
    ring
  let D₀ := ∑' j, c j
  have hD : 0 ≤ D₀ := tsum_nonneg hc
  let M := D₀/δ + 1
  have hM : 0 < M := by unfold M; positivity
  have hmδ : D₀ < δ*M := by unfold M; rw [mul_add, mul_div_cancel₀ _ hδ.ne']; linarith
  refine ⟨M,hM.le,?_⟩
  filter_upwards [hm, eventually_ge_atTop (q+1)] with n h₂ hrn
  have hn0 : 0 < n := by omega
  let x := fun A : Adj n => coord n q (normalized (q+1) A)
  let V := fun j => level n j q
  have hS : 0 ≤ S := zero_le_one.trans h.weight
  refine fraction_of_mean hrn _ hM hmδ (fun A => wt_nonneg n hS _) ?_
  calc
    _ ≤ ∑ A ∈ graphs n (q+1), ∑ j ∈ range (n / d + 1), |x A j| * wt n S (V j) :=
      sum_le_sum fun A _ => wt_sum hS _ (x A) V
    _ ≤ ∑ j ∈ range (n / d + 1), (graphs n (q+1)).card * c j := by
      rw [sum_comm]
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_range_succ_iff.mp hj
      rw [← sum_mul]
      have hx : ∑ A ∈ graphs n (q+1), |x A j| ≤ (graphs n (q+1)).card * D j :=
        abs_sum_of_squares (graphs n (q+1)) (fun A => x A j) (hd j) (h₂ j hj')
      have hv : wt n S (V j) ≤ b^j := wt_level_initial h hn0 hj'
      unfold c
      rw [← mul_assoc]
      exact mul_le_mul hx hv (wt_nonneg n hS _) (mul_nonneg (by positivity) (hd j).le)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun j _ => hc j)) (by positivity)

end Virial.RandomMatching.SmallLevels
