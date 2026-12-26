import Virial.PositiveAxis
import Virial.EntropySeries

/-!
# Legendre entropy at low density

For density p and fugacity z, put U = 2 P'(z). Then z U = p and U(0)
is the degree. This removes the apparent singularity in log(p/z) before
taking the Taylor series. No fixed-cardinality asymptotic is assumed.
-/

noncomputable section
open MeasureTheory Set Filter FormalMultilinearSeries
open scoped Topology

namespace Virial.Spectral
open Virial.Signs

def entropy (μ : Measure ℝ) (B p : ℝ) : ℝ :=
  equationOfState μ B p - p / 2 * Real.log (fugacity μ B p)

def entropyBase (D p : ℝ) : ℝ :=
  (p * Real.log D - p * Real.log p - 2 * (1 - p) * Real.log (1 - p) - p) / 2

def slopeFactor (μ : Measure ℝ) (B p : ℝ) : ℝ :=
  2 * deriv (pressure μ B) (fugacity μ B p)

def correction (μ : Measure ℝ) (B D p : ℝ) : ℝ :=
  equationOfState μ B p + p / 2 * (Real.log (slopeFactor μ B p) - Real.log D) +
    (1 - p) * Real.log (1 - p) + p / 2

private lemma log_analytic {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.log x := by
  have ha : AnalyticAt ℝ Real.exp (Real.log x) := analyticAt_rexp
  have hn : deriv Real.exp (Real.log x) ≠ 0 := by
    rw [Real.deriv_exp]
    exact (Real.exp_pos _).ne'
  have h : AnalyticAt ℝ (Real.log ∘ Real.exp) (Real.log x) := by
    simpa only [Function.comp_def, Real.log_exp] using
      (show AnalyticAt ℝ (fun u : ℝ => u) (Real.log x) from analyticAt_id)
  simpa only [Real.exp_log hx] using (analyticAt_comp_iff_of_deriv_ne_zero ha hn).mp h

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {B D : ℝ}
  (hm : 0 < ∫ y in Icc 0 B, y ∂μ)

include hm

theorem slopeFactor_zero :
    slopeFactor μ B 0 = ∫ y in Icc 0 B, y ∂μ := by
  rw [slopeFactor, fugacity_zero hm, (pressure_hasDerivAt μ B (le_refl (0 : ℝ))).deriv]
  simp only [zero_mul, add_zero, div_one, integral_div]
  ring

theorem slopeFactor_analytic : AnalyticAt ℝ (slopeFactor μ B) 0 := by
  have hz := fugacity_analytic hm (mem_activityInterval B (le_refl (0 : ℝ)))
  rw [rho_zero] at hz
  have hp := pressure_analytic μ (mem_activityInterval B (le_refl (0 : ℝ)))
  exact (show AnalyticAt ℝ (fun _ : ℝ => (2 : ℝ)) 0 from analyticAt_const).mul
    (hp.deriv.comp_of_eq hz (fugacity_zero hm))

omit hm [IsProbabilityMeasure μ] in
private lemma correction_at (D : ℝ) {p : ℝ} (hp : p < 1)
    (hM : AnalyticAt ℝ (equationOfState μ B) p)
    (hs : AnalyticAt ℝ (slopeFactor μ B) p) (hU : 0 < slopeFactor μ B p) :
    AnalyticAt ℝ (correction μ B D) p := by
  have hlog := (log_analytic hU).comp hs
  have hi : AnalyticAt ℝ (fun x : ℝ => x / 2) p := analyticAt_id.div_const
  have hj : AnalyticAt ℝ (fun x : ℝ => 1 - x) p := analyticAt_const.sub analyticAt_id
  have hl : AnalyticAt ℝ (fun x : ℝ => Real.log (1 - x)) p :=
    (log_analytic (sub_pos.mpr hp)).comp hj
  exact ((hM.add (hi.mul (hlog.sub analyticAt_const))).add (hj.mul hl)).add hi

theorem correction_analytic (D : ℝ) : AnalyticAt ℝ (correction μ B D) 0 := by
  have hM := equation_analytic hm (mem_activityInterval B (le_refl (0 : ℝ)))
  rw [rho_zero] at hM
  exact correction_at D one_pos hM (slopeFactor_analytic hm) (by rw [slopeFactor_zero hm]; exact hm)

/-- The selected global inverse and the analytic local inverse coincide on
a neighborhood, including negative arguments when centered at zero. -/
theorem fugacity_inverse_near {t : ℝ} (ht : t ∈ activityInterval B) :
    ∀ᶠ p in 𝓝 (rho μ B t), rho μ B (fugacity μ B p) = p := by
  have ha := rho_analytic μ ht
  have hn := (rho_deriv_pos hm ht).ne'
  let z := ha.hasStrictDerivAt.localInverse _ _ _ hn
  have hz : AnalyticAt ℝ z (rho μ B t) := ha.analyticAt_localInverse hn
  have he : z (rho μ B t) = t :=
    (ha.hasStrictDerivAt.eventually_left_inverse hn).self_of_nhds
  have hmem : ∀ᶠ p in 𝓝 (rho μ B t), z p ∈ activityInterval B :=
    hz.continuousAt.eventually ((open_activityInterval B).mem_nhds (by rw [he]; exact ht))
  filter_upwards [hmem, ha.hasStrictDerivAt.eventually_right_inverse hn] with p hp heq
  exact Function.invFunOn_eq ⟨z p, hp, heq⟩

omit hm in
theorem slopeFactor_identity {p : ℝ} (hp : rho μ B (fugacity μ B p) = p)
    (hz : fugacity μ B p ∈ activityInterval B) :
    fugacity μ B p * slopeFactor μ B p = p := by
  calc
    _ = rho μ B (fugacity μ B p) := by rw [rho_eq_deriv μ hz, slopeFactor]; ring
    _ = _ := hp

theorem slopeFactor_near :
    ∀ᶠ p in 𝓝 (0 : ℝ), fugacity μ B p * slopeFactor μ B p = p := by
  have hi := fugacity_inverse_near hm (mem_activityInterval B (le_refl (0 : ℝ)))
  have hz := fugacity_analytic hm (mem_activityInterval B (le_refl (0 : ℝ)))
  rw [rho_zero] at hi hz
  have hn := hz.continuousAt.tendsto
  rw [fugacity_zero hm] at hn
  filter_upwards [hi, hn.eventually ((open_activityInterval B).mem_nhds
    (mem_activityInterval B (le_refl (0 : ℝ))))] with p hp hmem
  exact slopeFactor_identity hp hmem

theorem correction_deriv (D : ℝ) :
    ∀ᶠ p in 𝓝 (0 : ℝ), deriv (correction μ B D) p =
      (Real.log (slopeFactor μ B p) - Real.log D) / 2 - Real.log (1 - p) := by
  have hz := fugacity_analytic hm (mem_activityInterval B (le_refl (0 : ℝ)))
  rw [rho_zero] at hz
  have hn := hz.continuousAt.tendsto
  rw [fugacity_zero hm] at hn
  have hU := slopeFactor_analytic hm
  have hu0 : 0 < slopeFactor μ B 0 := by rw [slopeFactor_zero hm]; exact hm
  have hpos := hU.continuousAt.eventually (lt_mem_nhds hu0)
  filter_upwards [hz.eventually_analyticAt, hU.eventually_analyticAt, hpos,
    (slopeFactor_near hm).eventually_nhds, gt_mem_nhds (show (0 : ℝ) < 1 from one_pos),
    hn.eventually ((open_activityInterval B).mem_nhds (mem_activityInterval B (le_refl (0 : ℝ))))]
    with p hzp hup hposp he hlt hmem
  have hu : slopeFactor μ B p ≠ 0 := (show 0 < slopeFactor μ B p from hposp).ne'
  have h1 : 1 - p ≠ 0 := (sub_pos.mpr (show p < 1 from hlt)).ne'
  have dz := hzp.differentiableAt.hasDerivAt
  have du := hup.differentiableAt.hasDerivAt
  have hp := hasDerivAt_id' p
  have hprod : deriv (fugacity μ B) p * slopeFactor μ B p +
      fugacity μ B p * deriv (slopeFactor μ B) p = 1 :=
    (dz.mul du).unique (hp.congr_of_eventuallyEq he)
  have dM : HasDerivAt (equationOfState μ B)
      (slopeFactor μ B p / 2 * deriv (fugacity μ B) p) p := by
    have hd := (pressure_analytic μ hmem).differentiableAt.hasDerivAt.comp p dz
    unfold slopeFactor
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact hd
  have dp := hp.div_const 2
  have ds := hp.const_sub 1
  have hd := ((dM.add (dp.mul ((du.log hu).sub_const (Real.log D)))).add
    (ds.mul (ds.log h1))).add dp
  rw [show deriv (correction μ B D) p = _ from hd.deriv]
  have hk : p * deriv (slopeFactor μ B) p / slopeFactor μ B p =
      fugacity μ B p * deriv (slopeFactor μ B) p := by
    rw [div_eq_iff hu]
    have heq : fugacity μ B p * slopeFactor μ B p = p := he.self_of_nhds
    linear_combination -deriv (slopeFactor μ B) p * heq
  have hj : (1 - p) * (-1 / (1 - p)) = -1 := by field_simp
  try dsimp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, id_eq]
  linear_combination hk / 2 + hj + hprod / 2

theorem entropy_euler (D : ℝ) :
    ∀ᶠ p in 𝓝 (0 : ℝ), equationOfState μ B p =
      correction μ B D p - p * deriv (correction μ B D) p - Real.log (1-p) - p / 2 := by
  filter_upwards [correction_deriv hm D] with p hp
  rw [hp, correction]
  ring

theorem FullRange.correction_analyticOn (h : FullRange μ B) (D : ℝ) :
    AnalyticOnNhd ℝ (correction μ B D) (Ico 0 1) := by
  rintro p ⟨hp, hp1⟩
  rcases hp.eq_or_lt with h0 | hp
  · subst p
    exact correction_analytic hm D
  obtain ⟨t, ht, rfl⟩ := h p hp hp1
  have hu := mem_activityInterval B ht.le
  have hz := fugacity_rho hm hu
  apply correction_at D hp1 (Spectral.equation_analytic hm hu)
  · exact (show AnalyticAt ℝ (fun _ : ℝ => (2 : ℝ)) (rho μ B t) from analyticAt_const).mul
      ((pressure_analytic μ hu).deriv.comp_of_eq (fugacity_analytic hm hu) hz)
  · have he : rho μ B (fugacity μ B (rho μ B t)) = rho μ B t := by rw [hz]
    have heq := slopeFactor_identity he (by rw [hz]; exact hu)
    rw [hz] at heq
    exact pos_of_mul_pos_right (hp.trans_eq heq.symm) ht.le

/-- The ordinary Legendre derivative on the entire physical interval. -/
theorem entropy_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (entropy μ B) (-Real.log t / 2) (rho μ B t) := by
  have hu := mem_activityInterval B ht.le
  have he := fugacity_rho hm hu
  have dz := (fugacity_analytic hm hu).differentiableAt.hasDerivAt
  have hv : HasDerivAt (pressure μ B) (rho μ B t / (2 * t)) (fugacity μ B (rho μ B t)) := by
    rw [he]
    exact pressure_deriv μ B ht
  have hs := (hv.comp (rho μ B t) dz).sub
    (((hasDerivAt_id' (rho μ B t)).div_const 2).mul (dz.log (he.trans_ne ht.ne')))
  convert hs using 1
  rw [he]
  field_simp
  ring

/-- Identify the analytic correction with the physical residual. -/
theorem entropy_split {t : ℝ} (ht : 0 < t) (D : ℝ) :
    entropy μ B (rho μ B t) = entropyBase D (rho μ B t) + correction μ B D (rho μ B t) := by
  have hu := mem_activityInterval B ht.le
  have he := fugacity_rho hm hu
  have hp := rho_strictMono hm (mem_activityInterval B (le_refl (0 : ℝ))) hu ht
  rw [rho_zero] at hp
  have hz : t * slopeFactor μ B (rho μ B t) = rho μ B t := by
    rw [slopeFactor, he]
    exact (show t * (2 * deriv (pressure μ B) t) = 2 * t * deriv (pressure μ B) t by
      ring).trans (rho_eq_deriv μ hu).symm
  have hn : slopeFactor μ B (rho μ B t) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hz
    exact hp.ne hz
  have hl := Real.log_mul ht.ne' hn
  rw [hz] at hl
  rw [entropy, entropyBase, correction, he, hl]
  ring

end Virial.Spectral
