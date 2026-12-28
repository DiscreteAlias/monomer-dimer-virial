import Virial.RandomGraphPoisson

/-!
# Critical norms and rescaled coefficients on the same joint law

The logarithmic coupling transfers the unnormalized critical absolute
sum and every rescaled coefficient, simultaneously up to the cutoff.
The errors multiplied by the square root of the graph size tend to zero
in probability. This is a comparison to the Poisson statistics, without
assuming a limit law for either of them.
-/

noncomputable section
open Filter Topology Finset
namespace Virial.RandomMatching.Inventory

variable {n r m : ℕ} {c : ℝ}

def criticalSum (r m : ℕ) (f : ℕ → ℝ) :=
  ∑ j ∈ Icc 1 m, criticalRadius r ^ j * |f j|

def rescaled (r : ℕ) (f : ℕ → ℝ) (j : ℕ) :=
  (j:ℝ)^(3/4:ℝ) * criticalRadius r ^ j * f j

def criticalControl (r : ℕ) (ε : ℝ) (A : Adj n) (v : Vector m) : Prop :=
  let f := coeff n (logError r A)
  let g := cycleTarget r (extend v)
  Real.sqrt n * |criticalSum r m f - criticalSum r m g| < ε ∧
    ∀ j, 1 ≤ j → j ≤ m → Real.sqrt n * |rescaled r f j - rescaled r g j| < ε

theorem criticalControl_of_weighted (hr : 3 ≤ r) {ε : ℝ} (p : Pairing n r) (v : Vector m)
    (h : Real.sqrt n * weightedPrefix m p (extend v) < ε) :
    criticalControl r ε (pairGraph p) v := by
  let f := coeff n (sampleLog p)
  let g := cycleTarget r (extend v)
  let w := fun j : ℕ => (j:ℝ) * criticalRadius r ^ j * |f j - g j|
  have hp := zero_lt_one.trans (criticalRadius_bounds hr).1
  have hw (j : ℕ) : 0 ≤ w j := by unfold w; positivity
  have ht (x : ℝ) (hx : x ≤ ∑ j ∈ range (m+1), w j) : Real.sqrt n * x < ε :=
    (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _)).trans_lt h
  change Real.sqrt n * |criticalSum r m f - criticalSum r m g| < ε ∧
    ∀ j, 1 ≤ j → j ≤ m → Real.sqrt n * |rescaled r f j - rescaled r g j| < ε
  constructor
  · apply ht
    rw [criticalSum,criticalSum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b := ∑ j ∈ Icc 1 m, w j) (sum_le_sum fun j hj => ?_)
      (sum_le_sum_of_subset_of_nonneg (fun i hi =>
        mem_range_succ_iff.mpr (mem_Icc.mp hi).2) (fun j _ _ => hw j))
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
    rw [← mul_sub, abs_mul, abs_of_pos (pow_pos hp _)]
    exact mul_le_mul (le_mul_of_one_le_left (by positivity) hj')
      (abs_abs_sub_abs_le _ _) (abs_nonneg _) (by positivity)
  · intro j hj hm
    apply ht
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
    have hb : (j:ℝ)^(3/4:ℝ) ≤ (j:ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hj' (by norm_num : (3/4:ℝ) ≤ 1)
    refine le_trans ?_ (single_le_sum (f := w) (fun i _ => hw i) (mem_range_succ_iff.mpr hm))
    unfold rescaled w
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ (j:ℝ)^(3/4:ℝ) * criticalRadius r ^ j)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity))
      (abs_nonneg _)

theorem graph_critical_coupling (hr : 3 ≤ r) (hc : 0 < c)
    (hu : c < 1 / Real.log ((r:ℝ)-1)) :
    ∃ T : ∀ n, GraphTable n (logCut c n),
      (∀ᶠ n in atTop, GraphMarginals r (T n)) ∧
      ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        1-δ < graphEvent (T n) (fun A v =>
          coefficientControl r K A v ∧ criticalControl r ε A v) := by
  obtain ⟨_,J,_,hj,hg⟩ := logarithmic_poisson hr hc hu
  refine ⟨fun n => graphTable (J n),?_,?_⟩
  · filter_upwards [eventually_ge_atTop r,hj] with n hn h
    exact graphTable_marginals hn h.1
  intro δ hd
  obtain ⟨K,hK,h⟩ := hg δ hd
  refine ⟨K,hK,?_⟩
  intro ε he
  filter_upwards [hj,h,weighted_cutoff_small hr hc hu K hK he] with n h₁ h₂ h₃
  refine h₂.trans_le (onMatch_graph_lower h₁.1
    (fun p v => prefixDistance (logCut c n) p (extend v) ≤ K * prefixRate n (logCut c n))
    (fun A v => coefficientControl r K A v ∧ criticalControl r ε A v) ?_)
  intro p hp h₄
  exact ⟨⟨graphObserved_eq hp _,h₄⟩,criticalControl_of_weighted hr p _ (h₃ p _ h₄)⟩

end Virial.RandomMatching.Inventory
