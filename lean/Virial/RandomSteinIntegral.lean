import Virial.RandomSteinSmooth

/-!
# Integrating the Poisson second difference estimate

Use the continuous bound 6 / (1 + u M) to integrate across both regimes,
including the endpoint at zero. The parameter u is one minus the survival
probability. The change of variables leaves one power of the survival factor.
-/

noncomputable section
open Filter MeasureTheory
namespace Virial.RandomMatching.Stein.Smoothing

theorem smooth_integral {M : ℝ} (hM : 0 < M) (F : ℝ → ℝ)
    (h : ∀ u : ℝ, 0 < u → u ≤ 1 → |F u| ≤ (1-u) * min 4 (2 / (u*M))) :
    |∫ u in (0:ℝ)..1, F u| ≤ 6 * Real.log (1+M) / M := by
  let g : ℝ → ℝ := fun u => 6 / (1+u*M)
  let G : ℝ → ℝ := fun u => 6 * Real.log (1+u*M) / M
  have hu (u : ℝ) (hu : u ∈ Set.uIcc (0:ℝ) 1) : 0 < 1+u*M := by
    rw [Set.uIcc_of_le zero_le_one] at hu
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hu.1 hM.le)
  have hc : ContinuousOn g (Set.uIcc (0:ℝ) 1) :=
    continuousOn_const.div (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      (fun u hx => (hu u hx).ne')
  have hi : IntervalIntegrable g volume 0 1 := hc.intervalIntegrable
  have hd (u : ℝ) (hx : u ∈ Set.uIcc (0:ℝ) 1) : HasDerivAt G (g u) u := by
    have hh := (((((hasDerivAt_id' u).mul_const M).const_add (1:ℝ)).log
      (hu u hx).ne').const_mul 6).div_const M
    convert hh using 1
    unfold g
    have hp := hu u hx
    field_simp
  have he : (∫ u in (0:ℝ)..1, g u) = 6 * Real.log (1+M) / M := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    simp [G]
  rw [← he, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun u hx => ?_) hi
  rw [Real.norm_eq_abs]
  have hp := hx.1
  have hm : 0 < u*M := mul_pos hp hM
  have hb := min_le_right (4:ℝ) (2/(u*M))
  have hl := min_le_left (4:ℝ) (2/(u*M))
  have hn : 0 ≤ min (4:ℝ) (2/(u*M)) := le_min (by norm_num) (by positivity)
  refine (h u hp hx.2).trans ((mul_le_of_le_one_left hn (sub_le_self _ hp.le)).trans ?_)
  unfold g
  rw [le_div_iff₀ (by positivity),mul_add,mul_one]
  exact (add_le_add hl ((le_div_iff₀ hm).mp hb)).trans (by norm_num)

/-- With M bounded by q^m, the cost is at most a constant times m/M. -/
theorem smooth_integral_order {M q : ℝ} {m : ℕ} (hM : 0 < M) (hq : 1 ≤ q)
    (hm : 1 ≤ m) (hmax : M ≤ q^m) (F : ℝ → ℝ)
    (h : ∀ u : ℝ, 0 < u → u ≤ 1 → |F u| ≤ (1-u) * min 4 (2 / (u*M))) :
    |∫ u in (0:ℝ)..1, F u| ≤ (6 * Real.log (2*q)) * m / M := by
  have hp : (1:ℝ) + M ≤ (2*q)^m := by
    rw [mul_pow]
    have h₂ : (2:ℝ) ≤ 2^m := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm
    have h₁ : 1 ≤ q^m := one_le_pow₀ hq
    exact (show (1:ℝ) + M ≤ 2 * q^m by linarith).trans
      (mul_le_mul_of_nonneg_right h₂ (zero_le_one.trans h₁))
  have hx := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hx
  refine (smooth_integral hM F h).trans (div_le_div_of_nonneg_right ?_ hM.le)
  linarith

end Virial.RandomMatching.Stein.Smoothing
