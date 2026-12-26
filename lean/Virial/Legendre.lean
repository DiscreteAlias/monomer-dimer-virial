import Virial.PhysicalSeries

/-!
# Endpoint of the density curve and the entropy minimum

The root law saturates at one. Every interior density has exactly one
positive activity, and its Legendre entropy is the strict minimum of the
real pressure minus the density term. No assertion about coefficients of
a finite matching polynomial is used in the minimum argument.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace Virial.Spectral

variable {X : Type*} [DecidableEq X] {G : SimpleGraph X} [G.LocallyFinite]
  {n : ℕ} {r : X} {A : TreeSpace X →L[ℂ] TreeSpace X} {μ : Measure ℝ}
  {B : ℝ}

/-- No finite activity reaches density one. -/
theorem RootLaw.rho_lt_one (law : RootLaw G r n A μ) (hd : G.IsRegularOfDegree (n+1))
    {t : ℝ} (ht : 0 ≤ t) : rho μ (4 * n) t < 1 := by
  letI := law.probability
  have hu : 0 < t + 1 := by linarith
  have h := Truncation.limit law hd hu
  have h0 : 0 ≤ 1 - rho μ (4 * n) (t+1) :=
    ge_of_tendsto h (Eventually.of_forall fun k => (Truncation.bounds hu (k+1) {r} r
      (G := G)).1.le)
  exact (rho_strictMono law.moment_pos (mem_activityInterval _ ht)
    (mem_activityInterval _ hu.le) (lt_add_one t)).trans_le (sub_nonneg.mp h0)

theorem RootLaw.saturation (law : RootLaw G r n A μ) (hd : G.IsRegularOfDegree (n+1))
    (hb : G.IsBipartite) (hs : ∀ y : X, ∃ e : G ≃g G, e r = y) :
    Tendsto (rho μ (4 * n)) atTop (𝓝 1) := by
  letI := law.probability
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb'
    obtain ⟨p, hp, hp'⟩ := exists_between (max_lt (show (0 : ℝ) < 1 from one_pos) hb')
    obtain ⟨t, ht, heq⟩ := law.fullRange hd hb hs p ((le_max_left _ _).trans_lt hp) hp'
    filter_upwards [eventually_gt_atTop t] with u hu
    have hlt := rho_strictMono law.moment_pos (mem_activityInterval _ ht.le)
      (mem_activityInterval _ (ht.trans hu).le) hu
    rw [heq] at hlt
    exact ((le_max_right _ _).trans_lt hp).trans hlt
  · intro b hb'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (law.rho_lt_one hd ht).trans hb'

variable [IsProbabilityMeasure μ]

/-- The pressure defines entropy by a strict variational principle on
the interior. This identifies the function whose coefficients were used. -/
theorem FullRange.entropy_minimum (h : FullRange μ B)
    (hm : 0 < ∫ y in Icc 0 B, y ∂μ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    0 < fugacity μ B p ∧ rho μ B (fugacity μ B p) = p ∧
    ∀ u : ℝ, 0 < u → u ≠ fugacity μ B p →
      entropy μ B p < pressure μ B u - p / 2 * Real.log u := by
  obtain ⟨t, ht, he⟩ := h p hp hp1
  have hz : fugacity μ B p = t := he ▸ fugacity_rho hm (mem_activityInterval B ht.le)
  rw [hz]
  refine ⟨ht, he, ?_⟩
  let F (u : ℝ) := pressure μ B u - p / 2 * Real.log u
  have hder (u : ℝ) (hu : 0 < u) :
      HasDerivAt F ((rho μ B u - p) / (2 * u)) u := by
    convert (pressure_deriv μ B hu).sub ((Real.hasDerivAt_log hu.ne').const_mul (p / 2)) using 1
    field_simp
    ring
  have hmvt (a b : ℝ) (ha : 0 < a) (hab : a < b) :
      ∃ c ∈ Ioo a b, (rho μ B c - p) / (2 * c) = (F b - F a) / (b - a) :=
    exists_hasDerivAt_eq_slope F (fun c => (rho μ B c - p) / (2 * c)) hab
      (fun x hx => (hder x (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => hder x (ha.trans hx.1))
  intro u hu hne
  rw [entropy, equationOfState, Function.comp_apply, hz]
  change F t < F u
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨c, hc, heq⟩ := hmvt u t hu hlt
    have hc0 := hu.trans hc.1
    have hc' := rho_strictMono hm (mem_activityInterval _ hc0.le)
      (mem_activityInterval _ ht.le) hc.2
    rw [he] at hc'
    have hneg := div_neg_of_neg_of_pos (sub_neg.mpr hc') (mul_pos zero_lt_two hc0)
    rw [heq, div_lt_iff₀ (sub_pos.mpr hlt), zero_mul] at hneg
    exact sub_neg.mp hneg
  · obtain ⟨c, hc, heq⟩ := hmvt t u ht hlt
    have hc0 := ht.trans hc.1
    have hc' := rho_strictMono hm (mem_activityInterval _ ht.le)
      (mem_activityInterval _ hc0.le) hc.1
    rw [he] at hc'
    have hpos := div_pos (sub_pos.mpr hc') (mul_pos zero_lt_two hc0)
    rw [heq, lt_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hpos
    exact sub_pos.mp hpos

end Virial.Spectral
