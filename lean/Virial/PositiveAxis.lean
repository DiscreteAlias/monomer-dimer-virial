import Virial.RealActivity
import Virial.Vacancy
import Virial.VirialExpansion

/-!
# Continuation through every possible subunit virial radius

The spectral first moment alone does not rule out an atom at zero. The
bipartite vacancy estimate supplies the missing range statement. Agreement
with the power series is proved on the entire interval left of the radius.
-/

noncomputable section
open MeasureTheory Set Filter FormalMultilinearSeries
open scoped ENNReal Topology

namespace Virial.Spectral

open Virial.Signs Virial.Pressure

def FullRange (μ : Measure ℝ) (B : ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → ∃ t : ℝ, 0 < t ∧ rho μ B t = p

variable {X : Type*} [DecidableEq X] {G : SimpleGraph X} [G.LocallyFinite]
  {n : ℕ} {r : X} {A : TreeSpace X →L[ℂ] TreeSpace X} {μ : Measure ℝ}
  {B : ℝ} {m : ℕ → ℝ}

theorem RootLaw.fullRange (law : RootLaw G r n A μ) (hd : G.IsRegularOfDegree (n+1))
    (hb : G.IsBipartite) (hs : ∀ y : X, ∃ e : G ≃g G, e r = y) : FullRange μ (4 * n) := by
  letI := law.probability
  intro p hp hp1
  have hpos : 0 < 1 - p := sub_pos.mpr hp1
  let u := 1 / (((n : ℝ) + 1) * (1 - p) ^ 2)
  have hu : 0 < u := by unfold u; positivity
  have hpu : p ≤ rho μ (4 * n) u := by
    by_contra! h
    have hle : (1 - p) ^ 2 ≤ (1 - rho μ (4 * n) u) ^ 2 :=
      pow_le_pow_left₀ hpos.le (sub_le_sub_left h.le _) 2
    have he : u * ((n : ℝ) + 1) * (1 - p) ^ 2 = 1 := by
      rw [mul_assoc]
      unfold u
      rw [one_div, inv_mul_cancel₀ (by positivity)]
    have h1 := (mul_le_mul_of_nonneg_left hle (show 0 ≤ u * ((n : ℝ) + 1) by positivity)).trans
      (law.vacancy_bound hd hb hs hu)
    linarith only [h, hp1, h1, he]
  have hc : ContinuousOn (rho μ (4 * n)) (Icc 0 u) :=
    fun _ ht => (rho_analytic μ (mem_activityInterval _ ht.1)).continuousAt.continuousWithinAt
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hu.le hc
    (show p ∈ Icc (rho μ (4 * n) 0) (rho μ (4 * n) u) from
      ⟨by rw [rho_zero]; exact hp.le, hpu⟩)
  refine ⟨t, lt_of_le_of_ne ht.1 ?_, he⟩
  intro h
  rw [← h, rho_zero] at he
  exact hp.ne he

theorem FullRange.equation_analytic [IsProbabilityMeasure μ] (h : FullRange μ B)
    (hm : 0 < ∫ y in Icc 0 B, y ∂μ) :
    AnalyticOnNhd ℝ (equationOfState μ B) (Ico 0 1) := by
  rintro p ⟨h0, h1⟩
  rcases h0.eq_or_lt with he | hp
  · subst p
    simpa only [rho_zero] using
      Spectral.equation_analytic hm (mem_activityInterval B (le_refl (0 : ℝ)))
  · obtain ⟨t, ht, rfl⟩ := h p hp h1
    exact Spectral.equation_analytic hm (mem_activityInterval B ht.le)

/-- The real scalar series represents the actual equation of state at zero. -/
theorem VirialExpansion.real_germ [IsProbabilityMeasure μ] (ex : VirialExpansion A μ B m)
    (hm : 0 < ∫ y in Icc 0 B, y ∂μ) :
    HasFPowerSeriesAt (equationOfState μ B) (ofScalars ℝ m) 0 := by
  have ha : AnalyticAt ℝ (equationOfState μ B) 0 := by
    simpa only [rho_zero] using equation_analytic hm (mem_activityInterval B (le_refl (0 : ℝ)))
  have hf := ((ofScalars ℝ m).hasFPowerSeriesOnBall ex.radius_pos).hasFPowerSeriesAt
  have hz : Tendsto (rho μ B) (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) := by
    have h := (rho_analytic μ (mem_activityInterval B (le_refl (0 : ℝ)))).continuousAt.tendsto
    rw [rho_zero] at h
    refine tendsto_nhdsWithin_iff.mpr ⟨h.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have hh := rho_strictMono hm (mem_activityInterval B (le_refl (0 : ℝ)))
      (mem_activityInterval B ht'.le) ht'
    rw [rho_zero] at hh
    exact hh.ne'
  apply hf.congr
  apply (hf.analyticAt.frequently_eq_iff_eventually_eq ha).mp
  intro hn
  obtain ⟨t, hne, hsum, heq, ht⟩ := ((hz.eventually hn).and
    (((hz.mono_right nhdsWithin_le_nhds).eventually hf.eventually_hasSum).and
      (ex.physical.and self_mem_nhdsWithin))).exists
  rw [zero_add] at hsum
  apply hne
  simp only [Function.comp_apply, equationOfState, fugacity_rho hm
    (mem_activityInterval B (show 0 < t from ht).le)]
  have hs : HasSum (fun k => pressureSeries m k (fun _ => (rho μ B t : ℂ)))
      (((ofScalars ℝ m).sum (rho μ B t)) : ℂ) := by
    simpa only [pressureSeries, ofScalars_apply_eq, smul_eq_mul, Complex.ofRealCLM_apply,
      Complex.ofReal_mul, Complex.ofReal_pow] using hsum.mapL Complex.ofRealCLM
  exact Complex.ofReal_injective (hs.tsum_eq.symm.trans heq)

/-- Agreement of a real Taylor series with its analytic continuation holds
on the whole interval to the left of a possible positive singularity. -/
theorem continues_of_analytic {f : ℝ → ℝ} (hf : HasFPowerSeriesAt f (ofScalars ℝ m) 0)
    (ha : AnalyticOnNhd ℝ f (Ico 0 1))
    {R : ℝ} (hR : 0 < R) (h1 : R < 1) (hr : ENNReal.ofReal R ≤ radiusOf m) :
    Continues m R := by
  have hx (x : ℝ) (hx : x ∈ Ico 0 R) :
      x ∈ Metric.eball (0 : ℝ) (ofScalars ℝ m).radius := by
    apply mem_eball_zero_iff.mpr
    rw [Real.enorm_of_nonneg hx.1]
    exact (ENNReal.ofReal_lt_ofReal_iff hR |>.mpr hx.2).trans_le hr
  have hs : AnalyticOnNhd ℝ (ofScalars ℝ m).sum (Ico 0 R) :=
    fun x hmem => (ofScalars ℝ m).analyticOnNhd x (hx x hmem)
  have he : (ofScalars ℝ m).sum =ᶠ[𝓝 0] f := by
    filter_upwards [hf.eventually_hasSum] with x heq
    rw [zero_add] at heq
    exact heq.tsum_eq
  have heq := hs.eqOn_of_preconnected_of_eventuallyEq
    (ha.mono (show Ico 0 R ⊆ Ico (0 : ℝ) 1 from fun _ hx => ⟨hx.1, hx.2.trans h1⟩))
    isPreconnected_Ico (show (0 : ℝ) ∈ Ico 0 R from ⟨le_rfl, hR⟩) he
  refine ⟨f, ha R ⟨hR.le, h1⟩, fun x h0 hlt => ?_⟩
  rw [← heq (show x ∈ Ico 0 R from ⟨h0.le, hlt⟩)]
  simpa only [ofScalars_apply_eq, smul_eq_mul] using
    (ofScalars ℝ m).hasSum (hx x ⟨h0.le, hlt⟩)

/-- On physical densities below both one and the radius, the whole series
sums to the Legendre pressure. In particular its continuation is analytic
at a positive radius strictly below one. -/
theorem VirialExpansion.continues [IsProbabilityMeasure μ] (ex : VirialExpansion A μ B m)
    (hm : 0 < ∫ y in Icc 0 B, y ∂μ) (h : FullRange μ B)
    {R : ℝ} (hR : 0 < R) (h1 : R < 1) (hr : ENNReal.ofReal R ≤ radiusOf m) :
    Continues m R :=
  continues_of_analytic (ex.real_germ hm) (h.equation_analytic hm) hR h1 hr

end Virial.Spectral
