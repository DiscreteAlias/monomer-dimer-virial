import Virial.Consequences
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Real coefficients for the complex pressure germ

At a real argument where the sum is real, taking the real part of every
coefficient preserves the sum. An accumulation of such arguments at zero
identifies the projected series with the original analytic germ.
-/

open Filter FormalMultilinearSeries
open scoped Topology

namespace Virial.Pressure

private lemma real_coeff_hasSum {f : ℕ → ℂ} {x w : ℂ}
    (hx : x.im = 0) (hw : w.im = 0) (hs : HasSum (fun n => x ^ n • f n) w) :
    HasSum (fun n => x ^ n • ((f n).re : ℂ)) w := by
  have hx' : (x.re : ℂ) = x := Complex.ext rfl hx.symm
  have hw' : (w.re : ℂ) = w := Complex.ext rfl hw.symm
  have hterm (n : ℕ) : ((x ^ n * f n).re : ℂ) = x ^ n * ((f n).re : ℂ) := by
    have hn : ((x.re ^ n : ℝ) : ℂ) = x ^ n := by rw [Complex.ofReal_pow, hx']
    rw [← hn, Complex.re_ofReal_mul, Complex.ofReal_mul]
  simpa only [Complex.ofRealCLM_apply, Complex.reCLM_apply, smul_eq_mul, hterm, hw'] using
    (hs.mapL Complex.reCLM).mapL Complex.ofRealCLM

/-- Reality on a set accumulating at zero suffices for a positive-radius
real coefficient sequence in the normalization used for the sign tests. -/
theorem real_expansion {M : ℂ → ℂ} (ha : AnalyticAt ℂ M 0)
    (hr : ∃ᶠ x in 𝓝[≠] (0 : ℂ), x.im = 0 ∧ (M x).im = 0) :
    ∃ m : ℕ → ℝ, 0 < Signs.radiusOf m ∧ HasFPowerSeriesAt M (pressureSeries m) 0 := by
  obtain ⟨p, hp⟩ := ha
  let m : ℕ → ℝ := fun n => (p.coeff n).re
  have hpos : 0 < Signs.radiusOf m := by
    refine hp.radius_pos.trans_le ?_
    apply FormalMultilinearSeries.radius_le_of_le
    intro n
    rw [ofScalars_norm, norm_apply_eq_norm_coef, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm (p.coeff n)
  have hq : HasFPowerSeriesAt (pressureSeries m).sum (pressureSeries m) 0 :=
    ((pressureSeries m).hasFPowerSeriesOnBall
      (by rw [radius_complex_eq_real]; exact hpos)).hasFPowerSeriesAt
  refine ⟨m, hpos, hq.congr ?_⟩
  have he : ∀ᶠ x in 𝓝 (0 : ℂ), x.im = 0 ∧ (M x).im = 0 → (pressureSeries m).sum x = M x := by
    filter_upwards [hasFPowerSeriesAt_iff'.mp hp, hasFPowerSeriesAt_iff'.mp hq] with x hx hy hreal
    simp only [sub_zero] at hx hy
    apply hy.unique
    simpa only [pressureSeries, coeff_ofScalars, m] using
      real_coeff_hasSum (f := p.coeff) hreal.1 hreal.2 hx
  exact (hq.analyticAt.frequently_eq_iff_eventually_eq hp.analyticAt).mp
    (hr.mp (he.filter_mono nhdsWithin_le_nhds))

end Virial.Pressure
