import Virial.Pressure
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Real and complex pressure of a squared spectral measure

The real logarithm gives the pressure at nonnegative activity. On the upper
half-plane the principal logarithm yields its holomorphic continuation in
the square-root coordinate. In both cases the integrals can be differentiated
on compact neighborhoods of the parameter.
-/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace Virial.Spectral

variable (μ : Measure ℝ) (B : ℝ)

/-- Density in the positive activity variable. -/
def rho (t : ℝ) : ℝ := ∫ y in Icc 0 B, t * y / (1 + t * y) ∂μ

/-- Pressure per vertex in the positive activity variable. -/
def pressure (t : ℝ) : ℝ := ∫ y in Icc 0 B, Real.log (1 + t * y) / 2 ∂μ

/-- Principal branch of the pressure in the upper half-plane. -/
def V (z : ℂ) : ℂ := ∫ y in Icc 0 B, Complex.log (1 - (y : ℂ) / z ^ 2) / 2 ∂μ

theorem pressure_zero : pressure μ B 0 = 0 := by simp [pressure]

variable [IsProbabilityMeasure μ]

/-- A continuous parameter derivative has a uniform bound on a compact
neighborhood times the whole interval of integration. -/
theorem deriv_integral {𝕜 : Type*} [RCLike 𝕜] [LocallyCompactSpace 𝕜]
    (F D : 𝕜 → ℝ → 𝕜) {U : Set 𝕜} {t : 𝕜} (hU : IsOpen U) (ht : t ∈ U)
    (hF : ∀ x ∈ U, ContinuousOn (F x) (Icc 0 B))
    (hD : ∀ x ∈ U, ∀ y ∈ Icc 0 B, ContinuousAt (fun p : 𝕜 × ℝ => D p.1 p.2) (x, y))
    (hd : ∀ x ∈ U, ∀ y ∈ Icc 0 B, HasDerivAt (fun u => F u y) (D x y) x) :
    HasDerivAt (fun u => ∫ y in Icc 0 B, F u y ∂μ) (∫ y in Icc 0 B, D t y ∂μ) t := by
  obtain ⟨K, hK, hKt, hKU⟩ := exists_compact_subset hU ht
  have hcont : ContinuousOn (fun p : 𝕜 × ℝ => D p.1 p.2) (K ×ˢ Icc 0 B) :=
    fun p hp => (hD p.1 (hKU hp.1) p.2 hp.2).continuousWithinAt
  obtain ⟨C, hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  have hFi (x : 𝕜) (hx : x ∈ U) : Integrable (F x) (μ.restrict (Icc 0 B)) :=
    (hF x hx).integrableOn_Icc
  have hDt : ContinuousOn (D t) (Icc 0 B) := by
    intro y hy
    have hp : Continuous (fun v : ℝ => (t, v)) := by fun_prop
    exact ((hD t ht y hy).comp hp.continuousAt).continuousWithinAt
  have hDi : Integrable (D t) (μ.restrict (Icc 0 B)) := hDt.integrableOn_Icc
  have hmem : ∀ᵐ y ∂μ.restrict (Icc 0 B), y ∈ Icc 0 B := ae_restrict_mem measurableSet_Icc
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := fun _ => C) (mem_interior_iff_mem_nhds.mp hKt)
    (eventually_of_mem (hU.mem_nhds ht) fun x hx => (hFi x hx).aestronglyMeasurable)
    (hFi t ht) hDi.aestronglyMeasurable
    (hmem.mono fun y hy x hx => hC (x, y) ⟨hx, hy⟩) (integrable_const C)
    (hmem.mono fun y hy x hx => hd x (hKU hx) y hy)).2

theorem pressure_hasDerivAt_of_pos {t : ℝ} (ht : 0 < 1 + t * max B 0) :
    HasDerivAt (pressure μ B) (∫ y in Icc 0 B, y / (1 + t * y) / 2 ∂μ) t := by
  let U := {u : ℝ | 0 < 1 + u * max B 0}
  have hU : IsOpen U :=
    isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))
  have hmem : t ∈ U := ht
  have hne (u : ℝ) (hu : u ∈ U) (y : ℝ) (hy : y ∈ Icc 0 B) : 1 + u * y ≠ 0 := by
    apply ne_of_gt
    rcases le_total 0 u with h | h
    · exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg h hy.1)
    · exact lt_of_lt_of_le hu (add_le_add_right
        (mul_le_mul_of_nonpos_left (hy.2.trans (le_max_left B 0)) h) 1)
  refine deriv_integral μ B (fun u y => Real.log (1 + u * y) / 2)
    (fun u y => y / (1 + u * y) / 2) hU hmem ?_ ?_ ?_
  · intro u hu
    have hc : Continuous (fun y : ℝ => 1 + u * y) :=
      continuous_const.add (continuous_const.mul continuous_id)
    exact (hc.continuousOn.log (hne u hu)).div_const 2
  · intro u hu y hy
    have hc : Continuous (fun p : ℝ × ℝ => 1 + p.1 * p.2) :=
      continuous_const.add (continuous_fst.mul continuous_snd)
    exact (continuous_snd.continuousAt.div₀ hc.continuousAt (hne u hu y hy)).div_const 2
  · intro u hu y hy
    have h : HasDerivAt (fun x : ℝ => 1 + x * y) y u := by
      simpa only [one_mul] using ((hasDerivAt_id' u).mul_const y).const_add 1
    exact (h.log (hne u hu y hy)).div_const 2

theorem pressure_hasDerivAt {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (pressure μ B) (∫ y in Icc 0 B, y / (1 + t * y) / 2 ∂μ) t :=
  pressure_hasDerivAt_of_pos μ B (add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg ht (le_max_right _ _)))

theorem pressure_cont : ContinuousWithinAt (pressure μ B) (Ici 0) 0 :=
  (pressure_hasDerivAt μ B le_rfl).continuousAt.continuousWithinAt

theorem pressure_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (pressure μ B) (rho μ B t / (2 * t)) t := by
  have h : rho μ B t / (2 * t) = ∫ y in Icc 0 B, y / (1 + t * y) / 2 ∂μ := by
    rw [rho, ← integral_div]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    change t * y / (1 + t * y) / (2 * t) = y / (1 + t * y) / 2
    rw [show t * y / (1 + t * y) = y / (1 + t * y) * t by ring,
      mul_div_mul_right _ _ ht.ne']
  rw [h]
  exact pressure_hasDerivAt μ B ht.le

private lemma upper_ne {z : ℂ} (hz : 0 < z.im) : z ≠ 0 := by
  intro h
  rw [h, Complex.zero_im] at hz
  exact lt_irrefl _ hz

/-- If the logarithm argument were nonpositive real, multiplying by the
square of the parameter would force a nonnegative spectral value to be
strictly negative. -/
private lemma argument_mem {z : ℂ} {y : ℝ} (hz : 0 < z.im) (hy : 0 ≤ y) :
    1 - (y : ℂ) / z ^ 2 ∈ Complex.slitPlane := by
  let w := 1 - (y : ℂ) / z ^ 2
  have heq : (1 - w) * z ^ 2 = (y : ℂ) := by
    rw [show 1 - w = (y : ℂ) / z ^ 2 from sub_sub_cancel _ _,
      div_mul_cancel₀ _ (pow_ne_zero _ (upper_ne hz))]
  change 0 < w.re ∨ w.im ≠ 0
  by_cases hi : w.im = 0
  · left
    apply lt_of_not_ge
    intro hn
    have hp : 0 < 1 - w.re := sub_pos.mpr (hn.trans_lt zero_lt_one)
    have h := congrArg Complex.im heq
    simp only [pow_two, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, hi, sub_zero, zero_mul, add_zero, Complex.ofReal_im] at h
    have hre : z.re = 0 := by
      have hmul := (mul_eq_zero.mp h).resolve_left hp.ne'
      have hzero : z.re * z.im = 0 := by linarith
      exact (mul_eq_zero.mp hzero).resolve_right hz.ne'
    have hr := congrArg Complex.re heq
    simp only [pow_two, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, hi, hre, zero_mul, sub_zero, zero_sub, Complex.ofReal_re] at hr
    exact (mul_neg_of_pos_of_neg hp (neg_neg_of_pos (mul_pos hz hz))).not_ge (hr.symm ▸ hy)
  · exact Or.inr hi

private lemma kernel_den_ne {z : ℂ} {y : ℝ} (hz : 0 < z.im) (hy : 0 ≤ y) :
    (y : ℂ) - z ^ 2 ≠ 0 := by
  intro h
  apply Complex.slitPlane_ne_zero (argument_mem hz hy)
  rw [sub_eq_zero.mp h, div_self (pow_ne_zero _ (upper_ne hz)), sub_self]

private lemma log_derivative {z : ℂ} {y : ℝ} (hz : 0 < z.im) (hy : 0 ≤ y) :
    HasDerivAt (fun u : ℂ => Complex.log (1 - (y : ℂ) / u ^ 2) / 2)
      (-Pressure.kernel z y / z) z := by
  have hz0 := upper_ne hz
  have hden := kernel_den_ne hz hy
  have h := ((hasDerivAt_const z (y : ℂ)).fun_div (hasDerivAt_pow 2 z)
    (pow_ne_zero _ hz0)).const_sub 1
  have hd := (h.clog (argument_mem hz hy)).div_const 2
  have heq : 1 - (y : ℂ) / z ^ 2 = -(((y : ℂ) - z ^ 2) / z ^ 2) := by
    field_simp
    ring
  convert hd using 1
  rw [Pressure.kernel, heq, div_neg]
  norm_num
  field_simp

/-- The holomorphic derivative agrees with the density transform. -/
theorem V_deriv {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (V μ B) (-(∫ y in Icc 0 B, Pressure.kernel z y ∂μ) / z) z := by
  have ho : IsOpen {u : ℂ | 0 < u.im} := isOpen_lt continuous_const Complex.continuous_im
  rw [← integral_neg, ← integral_div]
  refine deriv_integral μ B (fun u y => Complex.log (1 - (y : ℂ) / u ^ 2) / 2)
    (fun u y => -Pressure.kernel u y / u) ho hz ?_ ?_ ?_
  · intro u hu
    have hc : Continuous (fun y : ℝ => 1 - (y : ℂ) / u ^ 2) :=
      continuous_const.sub (Complex.continuous_ofReal.div_const _)
    exact (hc.continuousOn.clog (fun _ hy => argument_mem hu hy.1)).div_const 2
  · intro u hu y hy
    have hc : Continuous (fun p : ℂ × ℝ => (p.2 : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_snd
    have hd : Continuous (fun p : ℂ × ℝ => (p.2 : ℂ) - p.1 ^ 2) :=
      hc.sub (continuous_fst.pow 2)
    have hn : (y : ℂ) - u ^ 2 ≠ 0 := kernel_den_ne hu hy.1
    have hc₀ : ContinuousAt (fun p : ℂ × ℝ => (p.2 : ℂ)) (u, y) := hc.continuousAt
    exact (hc₀.div₀ hd.continuousAt hn).neg.div₀ continuous_fst.continuousAt (upper_ne (z := u) hu)
  · exact fun _ hu _ hy => log_derivative hu hy.1

theorem V_analytic : AnalyticOnNhd ℂ (V μ B) {z : ℂ | 0 < z.im} := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt continuous_const Complex.continuous_im)
  exact fun _ hz => (V_deriv μ B hz).differentiableAt.differentiableWithinAt

omit [IsProbabilityMeasure μ] in
/-- Positive activity corresponds to the positive imaginary axis. -/
theorem V_eq_pressure {t : ℝ} (ht : 0 < t) :
    V μ B (Complex.I / (Real.sqrt t : ℂ)) = (pressure μ B t : ℂ) := by
  rw [V, pressure, ← integral_complex_ofReal]
  apply integral_congr_ae
  have hmem : ∀ᵐ y ∂μ.restrict (Icc 0 B), y ∈ Icc 0 B := ae_restrict_mem measurableSet_Icc
  filter_upwards [hmem] with y hy
  have hpos : 0 ≤ 1 + t * y := add_nonneg zero_le_one (mul_nonneg ht.le hy.1)
  have heq : 1 - (y : ℂ) / (Complex.I / (Real.sqrt t : ℂ)) ^ 2 = ((1 + t * y : ℝ) : ℂ) := by
    rw [div_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt ht.le,
      Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, div_div_eq_mul_div]
    ring
  change Complex.log (1 - (y : ℂ) / (Complex.I / (Real.sqrt t : ℂ)) ^ 2) / 2 =
    ((Real.log (1 + t * y) / 2 : ℝ) : ℂ)
  rw [heq, Complex.ofReal_div, Complex.ofReal_log hpos, Complex.ofReal_ofNat]

end Virial.Spectral
