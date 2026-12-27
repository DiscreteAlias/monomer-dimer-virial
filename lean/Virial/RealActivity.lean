import Virial.SpectralGerm
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Real activity on the full physical interval

Work on an open interval containing the entire nonnegative axis. This
lets the inverse used at zero agree with the physical inverse at every
positive density in the range. The only nondegeneracy needed is a
positive first moment.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace Virial.Spectral

def activityInterval (B : ℝ) : Set ℝ := {t | 0 < 1 + t * max B 0}

variable {μ : Measure ℝ} {B t : ℝ}

lemma open_activityInterval (B : ℝ) : IsOpen (activityInterval B) :=
  isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))

lemma mem_activityInterval (B : ℝ) (ht : 0 ≤ t) : t ∈ activityInterval B :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht (le_max_right _ _))

private lemma arg_pos (ht : t ∈ activityInterval B) {y : ℝ} (hy : y ∈ Icc 0 B) :
    0 < 1 + t * y := by
  rcases le_total 0 t with h | h
  · exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg h hy.1)
  · exact lt_of_lt_of_le ht (add_le_add_right
      (mul_le_mul_of_nonpos_left (hy.2.trans (le_max_left B 0)) h) 1)

lemma rho_zero (μ : Measure ℝ) (B : ℝ) : rho μ B 0 = 0 := by simp [rho]

/-- The inverse is used only at points in the image of this interval. -/
def fugacity (μ : Measure ℝ) (B : ℝ) : ℝ → ℝ :=
  Function.invFunOn (rho μ B) (activityInterval B)

def equationOfState (μ : Measure ℝ) (B : ℝ) : ℝ → ℝ :=
  pressure μ B ∘ fugacity μ B

variable [IsProbabilityMeasure μ]

theorem pressure_analytic (μ : Measure ℝ) [IsProbabilityMeasure μ] (ht : t ∈ activityInterval B) :
    AnalyticAt ℝ (pressure μ B) t := by
  let U := {z : ℂ | z.re ∈ activityInterval B}
  have ho : IsOpen U := (open_activityInterval B).preimage Complex.continuous_re
  have hs (u : ℂ) (hu : u ∈ U) (y : ℝ) (hy : y ∈ Icc 0 B) :
      1 + u * (y : ℂ) ∈ Complex.slitPlane := by
    left
    simpa only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero] using
        (show 0 < 1 + u.re * y from arg_pos (t := u.re) hu hy)
  have ha : AnalyticOnNhd ℂ (activityPressure μ B) U := by
    refine DifferentiableOn.analyticOnNhd ?_ ho
    exact fun _ hz => (activityPressure_deriv_on μ B ho hz hs).differentiableAt.differentiableWithinAt
  have hu : AnalyticAt ℝ (activityPressure μ B) (t : ℂ) :=
    (ha _ (show (t : ℂ) ∈ U from ht)).restrictScalars
  have hr := (Complex.reCLM.analyticAt _).comp (hu.comp (Complex.ofRealCLM.analyticAt t))
  apply hr.congr
  filter_upwards [(open_activityInterval B).mem_nhds ht] with s hs'
  change (activityPressure μ B (s : ℂ)).re = pressure μ B s
  suffices activityPressure μ B (s : ℂ) = (pressure μ B s : ℂ) by rw [this, Complex.ofReal_re]
  rw [activityPressure, pressure, ← integral_complex_ofReal]
  apply integral_congr_ae
  have hmem : ∀ᵐ y ∂μ.restrict (Icc 0 B), y ∈ Icc 0 B := ae_restrict_mem measurableSet_Icc
  filter_upwards [hmem] with y hy
  change Complex.log (1 + (s : ℂ) * y) / 2 = ((Real.log (1 + s * y) / 2 : ℝ) : ℂ)
  rw [Complex.ofReal_div, Complex.ofReal_log (arg_pos hs' hy).le, Complex.ofReal_ofNat,
    Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul]

theorem rho_eq_deriv (μ : Measure ℝ) [IsProbabilityMeasure μ] (ht : t ∈ activityInterval B) :
    rho μ B t = 2 * t * deriv (pressure μ B) t := by
  rw [(pressure_hasDerivAt_of_pos μ B (t := t) ht).deriv, rho, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  change t * y / (1 + t * y) = 2 * t * (y / (1 + t * y) / 2)
  ring

theorem rho_analytic (μ : Measure ℝ) [IsProbabilityMeasure μ] (ht : t ∈ activityInterval B) :
    AnalyticAt ℝ (rho μ B) t := by
  have hc : AnalyticAt ℝ (fun _ : ℝ => (2 : ℝ)) t := analyticAt_const
  apply ((hc.mul analyticAt_id).mul (pressure_analytic μ ht).deriv).congr
  filter_upwards [(open_activityInterval B).mem_nhds ht] with u hu
  exact (rho_eq_deriv μ hu).symm

theorem rho_deriv (μ : Measure ℝ) [IsProbabilityMeasure μ] (ht : t ∈ activityInterval B) :
    HasDerivAt (rho μ B) (∫ y in Icc 0 B, y / (1 + t * y) ^ 2 ∂μ) t := by
  refine deriv_integral μ B (fun u y => u * y / (1 + u * y))
    (fun u y => y / (1 + u * y) ^ 2) (open_activityInterval B) ht ?_ ?_ ?_
  · intro u hu
    have hc : Continuous (fun y : ℝ => u * y) := continuous_const.mul continuous_id
    exact hc.continuousOn.div (continuous_const.add hc).continuousOn
      (fun _ hy => (arg_pos hu hy).ne')
  · intro u hu y hy
    have hc : Continuous (fun p : ℝ × ℝ => 1 + p.1 * p.2) :=
      continuous_const.add (continuous_fst.mul continuous_snd)
    exact continuous_snd.continuousAt.div₀ (hc.pow 2).continuousAt
      (pow_ne_zero _ (arg_pos hu hy).ne')
  · intro u hu y hy
    have hd : HasDerivAt (fun v : ℝ => v * y) y u := by
      simpa only [one_mul] using (hasDerivAt_id' u).mul_const y
    convert hd.fun_div (hd.const_add 1) (arg_pos hu hy).ne' using 1
    ring

variable (hm : 0 < ∫ y in Icc 0 B, y ∂μ)
include hm

theorem rho_deriv_pos (ht : t ∈ activityInterval B) : 0 < deriv (rho μ B) t := by
  rw [(rho_deriv μ ht).deriv]
  have hmem : ∀ᵐ y ∂μ.restrict (Icc 0 B), y ∈ Icc 0 B := ae_restrict_mem measurableSet_Icc
  have hnn : 0 ≤ᵐ[μ.restrict (Icc 0 B)] fun y => y / (1 + t * y) ^ 2 :=
    hmem.mono fun _ hy => div_nonneg hy.1 (sq_nonneg _)
  have hi : IntegrableOn (fun y : ℝ => y / (1 + t * y) ^ 2) (Icc 0 B) μ := by
    have hc : Continuous (fun y : ℝ => 1 + t * y) :=
      continuous_const.add (continuous_const.mul continuous_id)
    exact (continuous_id.continuousOn.div (hc.pow 2).continuousOn
      (fun _ hy => pow_ne_zero _ (arg_pos ht hy).ne')).integrableOn_Icc
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) ?_
  intro he
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hi).mp he.symm
  apply hm.ne'
  apply integral_eq_zero_of_ae
  filter_upwards [hmem, hae] with y hy h
  change y = 0
  exact (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero _ (arg_pos ht hy).ne')

theorem rho_strictMono : StrictMonoOn (rho μ B) (activityInterval B) := by
  have hc : Convex ℝ (activityInterval B) := by
    intro x hx y hy a b ha hb hab
    simp only [activityInterval, mem_setOf_eq, smul_eq_mul] at *
    have hs : 0 < a * (1 + x * max B 0) + b * (1 + y * max B 0) := by
      rcases ha.eq_or_lt with h | h
      · rw [← h, zero_mul, zero_add, show b = 1 by linarith, one_mul]
        exact hy
      · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)
    linarith only [hs, hab]
  exact strictMonoOn_of_deriv_pos hc
    (fun _ ht => (rho_analytic μ ht).continuousAt.continuousWithinAt)
    (fun _ ht => rho_deriv_pos hm (interior_subset ht))

theorem fugacity_rho (ht : t ∈ activityInterval B) : fugacity μ B (rho μ B t) = t :=
  (rho_strictMono hm).injOn.leftInvOn_invFunOn ht

theorem fugacity_zero : fugacity μ B 0 = 0 := by
  simpa only [rho_zero] using fugacity_rho hm (mem_activityInterval B (le_refl (0 : ℝ)))

theorem fugacity_analytic (ht : t ∈ activityInterval B) :
    AnalyticAt ℝ (fugacity μ B) (rho μ B t) := by
  apply (analyticAt_comp_iff_of_deriv_ne_zero (g := fugacity μ B)
    (rho_analytic μ ht) (rho_deriv_pos hm ht).ne').mp
  apply analyticAt_id.congr
  filter_upwards [(open_activityInterval B).mem_nhds ht] with u hu
  exact (fugacity_rho hm hu).symm

theorem equation_analytic (ht : t ∈ activityInterval B) :
    AnalyticAt ℝ (equationOfState μ B) (rho μ B t) :=
  (pressure_analytic μ ht).comp_of_eq (fugacity_analytic hm ht) (fugacity_rho hm ht)

end Virial.Spectral
