import Virial.RandomSquare

/-!
# A stronger weight on a linear range of cubic matching counts

Project the normalized count vector onto levels through n / 1000000.
The projection agrees with the counts on the initial grid. Both the
entropy estimate and the geometric-series estimate improve on these
levels, giving a summable product at weight 1241 / 1000.
-/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching

variable {n j : ℕ}

theorem cubic_saddle_ratio {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/1000000) :
    (1 + 2 * saddle 2 x) / (Real.sqrt 2 * (1 + saddle 2 x)) ≤ 708/1000 := by
  have hv : 0 ≤ saddle 2 x := Real.sqrt_nonneg _
  have hl : saddle 2 x ≤ 1/2000 := by
    unfold saddle
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ (by linarith : 0 < 2 * (2 + 1 - x))]
    linarith
  have hs : 1414/1000 ≤ Real.sqrt 2 := by
    exact (Real.lt_sqrt_of_sq_lt (by norm_num : (1414/1000:ℝ)^2 < 2)).le
  have hp : 1414/1000 ≤ Real.sqrt 2 * (1 + saddle 2 x) :=
    hs.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  rw [div_le_iff₀ (by positivity : 0 < Real.sqrt 2 * (1 + saddle 2 x))]
  linarith

theorem cubic_exp_phi_le (hn : 0 < n) (hj : j ≤ n / 1000000) :
    Real.exp ((n : ℝ) * Phi 2 ((j : ℝ) / n)) ≤ (708/1000:ℝ)^j := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hj' : (j:ℝ) * 1000000 ≤ n := by
    exact_mod_cast (show j * 1000000 ≤ n by omega)
  have hu : (j:ℝ) / n ≤ 1/1000000 := by
    rw [div_le_div_iff₀ hn₀ (by norm_num : (0:ℝ) < 1000000)]
    linarith
  have h := mul_le_mul_of_nonneg_left
    (phi_le_of_ratio le_rfl (by positivity) (by linarith)
      (cubic_saddle_ratio (by positivity) hu)) hn₀.le
  rw [← mul_assoc, mul_div_cancel₀ _ hn₀.ne'] at h
  apply (Real.exp_le_exp.mpr h).trans
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 708/1000)]

theorem cubic_pairing_coord_decay (hj : 1 ≤ j) (hu : j ≤ n / 1000000) :
    (∑ p : Pairing n 3, (coord n 2 (pairRatio p) j)^2) ≤
      (Fintype.card (Pairing n 3):ℝ) *
        (2 * Real.exp 2 * ((j:ℝ)+1) * (708/1000:ℝ)^j)^2 := by
  have hjn : j ≤ n := by omega
  have hq : 2 ≤ (2:ℕ) := le_rfl
  have he : Real.exp ((n : ℝ) * Phi ((2:ℕ):ℝ) ((j : ℝ) / n)) ≤ (708/1000:ℝ)^j := by
    simpa only [Nat.cast_ofNat] using cubic_exp_phi_le (by omega) hu
  have ha := amplitude_nat_le_of_exp hq hj hjn he
    (shiftedSum_le_amplitudeEval hq hj hjn)
  have hpair := pairing_coord_second hq hj hjn
  refine hpair.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 2) (by positivity))
  · have := shiftedSum_nonneg hq hj hjn
    positivity
  · refine ha.trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    nlinarith [Real.sq_sqrt (by positivity : (0:ℝ) ≤ j), sq_nonneg (Real.sqrt j - 1)]

theorem cubic_projected_squares :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ j, j ≤ n / 1000000 →
      ∑ A ∈ graphs n 3, (coord n 2 (normalized 3 A) j)^2 ≤
      (graphs n 3).card * (C * ((j:ℝ)+1) * (708/1000)^j)^2 := by
  obtain ⟨c,hc,hs⟩ := simplicity_floor (by norm_num : 0 < (3:ℕ))
  let K := 2 * Real.exp 2
  have hk : 0 < K := by unfold K; positivity
  refine ⟨1 + K / Real.sqrt c, by positivity, ?_⟩
  filter_upwards [hs] with n hs
  intro j hj
  have hk' : 0 < K / Real.sqrt c := by positivity
  by_cases hz : j = 0
  · subst j
    have hzero (A : Adj n) : coord n 2 (normalized 3 A) 0 = 1 :=
      normalized_coord_zero (r := 3) A
    simp only [hzero, one_pow, sum_const, nsmul_eq_mul, mul_one,
      Nat.cast_zero, zero_add, pow_zero]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith : 1 ≤ 1 + K / Real.sqrt c))
  let x := ((j:ℝ)+1) * (708/1000:ℝ)^j
  have hb := mean_transfer hc hs (fun A => (coord n 2 (normalized 3 A) j)^2)
    (fun p => (coord n 2 (pairRatio p) j)^2)
    (fun _ hp => congrArg (fun f : ℕ → ℝ => (coord n 2 f j)^2)
      (funext (pairRatio_simple hp)).symm)
    (fun _ => sq_nonneg _) (sq_nonneg _) (cubic_pairing_coord_decay (by omega) hj)
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  change (K * ((j:ℝ)+1) * (708/1000)^j)^2 / c ≤
    ((1 + K / Real.sqrt c) * ((j:ℝ)+1) * (708/1000)^j)^2
  rw [mul_assoc K, mul_assoc (1 + K / Real.sqrt c)]
  change (K * x)^2 / c ≤ ((1 + K / Real.sqrt c) * x)^2
  have he : (K * x)^2 / c = (K / Real.sqrt c)^2 * x^2 := by
    rw [div_pow, Real.sq_sqrt hc.le, mul_pow, div_mul_eq_mul_div]
  rw [he, mul_pow (1 + K / Real.sqrt c) x]
  exact mul_le_mul_of_nonneg_right
    (by nlinarith : (K / Real.sqrt c)^2 ≤ (1 + K / Real.sqrt c)^2) (sq_nonneg x)

theorem cubic_wt_level (hn : 0 < n) (hj : j ≤ n / 1000000) :
    wt n (1241/1000) (level n j 2) ≤ (1412/1000:ℝ)^j := by
  let Q : ℝ := 3 - 1/1000000
  let S : ℝ := 1241/1000
  let f (l i : ℕ) :=
    (1 - (n : ℝ) / (((2:ℝ) + 1) * n - l)) / (1 - (i : ℝ) / (((2:ℝ) + 1) * n - l))
  have hC : 0 ≤ (Q - 1) / (Q - S) := by norm_num [Q, S]
  have hS : 1 ≤ S := by norm_num [S]
  have hf : ∀ l, l < j → wt n S (f l) ≤ (Q - 1) / (Q - S) := by
    intro l hl
    have hl' : (l:ℝ) * 1000000 ≤ n := by
      exact_mod_cast (show l * 1000000 ≤ n by omega)
    exact wt_level_factor (D := ((2:ℝ) + 1) * n - l) hn (by norm_num [Q] : 2 ≤ Q)
      hS (by norm_num [Q, S]) (by unfold Q; linarith)
  change wt n S (fun i => B n j i * ∏ l ∈ range j, f l i) ≤ _
  calc
    _ ≤ wt n S (B n j) * wt n S (fun i => ∏ l ∈ range j, f l i) :=
      wt_mul_le n hS (B n j) (fun i => ∏ l ∈ range j, f l i)
    _ ≤ S^j * ((Q - 1) / (Q - S))^j := by
      rw [wt_B (show j ≤ n by omega)]
      exact mul_le_mul_of_nonneg_left (wt_prod_range_le hS hC f hf)
        (pow_nonneg (zero_le_one.trans hS) _)
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by norm_num [Q,S]) (by norm_num [Q,S]) _

/-- Projection on the initial levels, evaluated on the whole grid. -/
def cubicProjection (A : Adj n) (i : ℕ) : ℝ :=
  ∑ j ∈ range (n / 1000000 + 1), coord n 2 (normalized 3 A) j * level n j 2 i

theorem cubicProjection_eq (A : Adj n) {i : ℕ} (hi : i ≤ n / 1000000) :
    cubicProjection A i = normalized 3 A i := by
  have he := level_expansion (show i ≤ n by omega) (le_refl (2:ℕ)) (normalized 3 A)
  simp only [Nat.cast_ofNat] at he
  refine Eq.trans ?_ he.symm
  refine sum_subset (range_mono (by omega : n / 1000000 + 1 ≤ n + 1)) ?_
  intro j _ hj
  rw [mem_range] at hj
  rw [level_zero_of_lt (by omega : i < j), mul_zero]

private theorem cubic_wt_sum {R : ℝ} (hR : 0 ≤ R) (m : ℕ)
    (a : ℕ → ℝ) (V : ℕ → ℕ → ℝ) :
    wt n R (fun i => ∑ j ∈ range m, a j * V j i) ≤
      ∑ j ∈ range m, |a j| * wt n R (V j) := by
  induction m with
  | zero => simp [wt_const_eq]
  | succ m ih =>
    simp only [sum_range_succ]
    refine (wt_add_le n hR _ _).trans (add_le_add ih ?_)
    exact (wt_const_mul n R (a m) (V m)).le

theorem cubic_projection_tight (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop,
      1-δ < fraction n 3 (fun A => wt n (1241/1000) (cubicProjection A) ≤ M) := by
  let a : ℝ := 708/1000
  let b : ℝ := 1412/1000
  have ha : 0 < a := by norm_num [a]
  have hb : 0 < b := by norm_num [b]
  obtain ⟨C,hC,hm⟩ := cubic_projected_squares
  let d := fun j : ℕ => C * ((j:ℝ)+1) * a^j
  let c := fun j : ℕ => d j * b^j
  have hd (j : ℕ) : 0 < d j := by unfold d; positivity
  have hc (j : ℕ) : 0 ≤ c j := mul_nonneg (hd j).le (pow_nonneg hb.le _)
  have hsum : Summable c := by
    have h' : ‖a*b‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha.le hb.le)]
      norm_num [a,b]
    have hser := ((summable_pow_mul_geometric_of_norm_lt_one 1 h').add
      (summable_geometric_of_norm_lt_one h')).mul_left C
    refine hser.congr (fun j => ?_)
    simp only [c,d,pow_one,mul_pow]
    ring
  let D := ∑' j, c j
  have hD : 0 ≤ D := tsum_nonneg hc
  let M := D/δ + 1
  have hM : 0 < M := by unfold M; positivity
  have hmδ : D < δ*M := by unfold M; rw [mul_add, mul_div_cancel₀ _ hδ.ne']; linarith
  refine ⟨M,hM.le,?_⟩
  filter_upwards [hm, eventually_ge_atTop 3] with n h₂ hrn
  have hn0 : 0 < n := by omega
  let x := fun A : Adj n => coord n 2 (normalized 3 A)
  let V := fun j => level n j 2
  let S := (1241:ℝ)/1000
  have hS : 0 ≤ S := by norm_num [S]
  refine fraction_of_mean hrn _ hM hmδ (fun A => wt_nonneg n hS _) ?_
  calc
    _ ≤ ∑ A ∈ graphs n 3, ∑ j ∈ range (n / 1000000+1), |x A j| * wt n S (V j) :=
      sum_le_sum fun A _ => cubic_wt_sum hS _ (x A) V
    _ ≤ ∑ j ∈ range (n / 1000000+1), (graphs n 3).card * c j := by
      rw [sum_comm]
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_range_succ_iff.mp hj
      rw [← sum_mul]
      have hx : ∑ A ∈ graphs n 3, |x A j| ≤ (graphs n 3).card * d j :=
        abs_sum_of_squares (graphs n 3) (fun A => x A j) (hd j) (h₂ j hj')
      have hv : wt n S (V j) ≤ b^j := cubic_wt_level hn0 hj'
      unfold c
      rw [← mul_assoc]
      exact mul_le_mul hx hv (wt_nonneg n hS _) (mul_nonneg (by positivity) (hd j).le)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun j _ => hc j)) (by positivity)

end Virial.RandomMatching
