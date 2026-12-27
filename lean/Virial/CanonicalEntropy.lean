import Virial.Legendre
import Virial.CanonicalLimit

/-! Identification of the entropy from the pressure with the limiting
log count per vertex. The inverse activity is used only below saturation. -/
noncomputable section
namespace Virial.Spectral
open Filter MeasureTheory Set Real
open scoped Topology

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {B : ℝ}

private theorem increasing_pair (h : FullRange μ B) (hm : 0 < ∫ y in Icc 0 B, y ∂μ) :
    ∃ x : ℝ, pressure μ B (exp x) < pressure μ B (exp (x+1)) := by
  obtain ⟨hz,_,hmin⟩ := h.entropy_minimum hm (p := 1/2) (by norm_num) (by norm_num)
  let z := fugacity μ B (1/2)
  have hn : exp (log z + 1) ≠ z := by
    intro he
    have hl := congrArg log he
    rw [log_exp] at hl
    linarith
  have hc := hmin _ (exp_pos _) hn
  change pressure μ B z - 1 / 2 / 2 * log z <
    pressure μ B (exp (log z + 1)) - 1 / 2 / 2 * log (exp (log z + 1)) at hc
  rw [log_exp] at hc
  refine ⟨log z,?_⟩
  rw [exp_log (show 0 < z from hz)]
  linarith only [hc]

/-- For any finite vertex sets with converging pressures, all matching
sizes approaching covered fraction p give the same canonical limit. -/
theorem FullRange.fixed_size (h : FullRange μ B) (hm : 0 < ∫ y in Icc 0 B, y ∂μ)
    {W : ℕ → Type*} [∀ j, DecidableEq (W j)]
    (G : ∀ j, SimpleGraph (W j)) [∀ j, (G j).LocallyFinite] (s : ∀ j, Finset (W j))
    (hv : Tendsto (fun j => ((s j).card : ℝ)) atTop atTop)
    (hP : ∀ t : ℝ, 0 < t → Tendsto (fun j => Dimer.logPressure (G j) (s j) t)
      atTop (𝓝 (pressure μ B t)))
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p < 1) (i : ℕ → ℕ)
    (hi : Tendsto (fun j => 2 * (i j : ℝ) / (s j).card) atTop (𝓝 p)) :
    Dimer.HasCanonicalEntropy G s i (entropy μ B p) := by
  rcases hp.eq_or_lt with he | hpos
  · subst p
    have h0 : entropy μ B 0 = 0 := by
      simp [entropy,equationOfState,fugacity_zero hm,pressure_zero]
    rw [h0]
    refine Dimer.canonical_zero G s i hv hP hi (increasing_pair h hm) ?_
    intro b hb
    have ht : Tendsto (pressure μ B) (𝓝[>] 0) (𝓝 0) := by
      have hc := (pressure_hasDerivAt μ B (le_refl (0 : ℝ))).continuousAt.tendsto
      rw [pressure_zero] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    obtain ⟨t,htb,hpos⟩ := ((ht.eventually (gt_mem_nhds hb)).and self_mem_nhdsWithin).exists
    exact ⟨t,hpos,htb⟩
  obtain ⟨hz,_,hmin⟩ := h.entropy_minimum hm hpos hp1
  let x := log (fugacity μ B p)
  have hx : pressure μ B (exp x) - p / 2 * x = entropy μ B p := by
    rw [show exp x = fugacity μ B p from exp_log hz]
    rfl
  rw [← hx]
  refine Dimer.canonical_of_minimum G s i hv hP hi x ?_
  intro y hy
  have hn : exp y ≠ fugacity μ B p := by
    intro he
    exact hy ((log_exp y).symm.trans (congrArg log he))
  rw [hx]
  simpa only [log_exp] using hmin _ (exp_pos y) hn

end Virial.Spectral
