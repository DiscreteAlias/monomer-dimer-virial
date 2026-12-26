import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-!
# Pressure as a function of density

This is the analytic obstruction on page 10 of the audit. The argument principle
must supply a repeated fiber. The access path and the interior of the contour
must lie in a preconnected set whose density image stays inside the stated disk.
We use a germ identity at a finite point of that set near infinity.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Virial.Pressure

variable {S U : Set ℂ} {g V M : ℂ → ℂ} {p w : ℂ}

/-- The two alternatives needed from a count with multiplicities of at least two. -/
def RepeatedFiber (g : ℂ → ℂ) (S : Set ℂ) (p : ℂ) : Prop :=
  (∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ g x = p ∧ g y = p) ∨
  (∃ x ∈ S, g x = p ∧ HasDerivAt g 0 x)

/-- Distinct points in the fiber contradict injectivity. At a critical point
the chain rule forces the pressure derivative to vanish. The open set gives
equality in a neighborhood, as required to compare derivatives. -/
theorem no_factorization (hopen : IsOpen S) (hinj : InjOn V S)
    (hnz : ∀ x ∈ S, deriv V x ≠ 0) (hfiber : RepeatedFiber g S p)
    (hM : DifferentiableAt ℂ M p) : ¬ EqOn (M ∘ g) V S := by
  intro heq
  rcases hfiber with ⟨x, hx, y, hy, hne, hgx, hgy⟩ | ⟨x, hx, hgx, hcrit⟩
  · apply hne
    apply hinj hx hy
    rw [← heq hx, ← heq hy, Function.comp_apply, Function.comp_apply, hgx, hgy]
  · have hMx : DifferentiableAt ℂ M (g x) := by rwa [hgx]
    have hlocal : V =ᶠ[𝓝 x] M ∘ g :=
      eventually_of_mem (hopen.mem_nhds hx) fun _ hz => (heq hz).symm
    have hzero := (hMx.hasDerivAt.comp x hcrit).congr_of_eventuallyEq hlocal
    exact hnz x hx (by simpa only [mul_zero] using hzero.deriv)

/-- A real mean-value argument on each segment. Dividing by the displacement
and multiplying by `I` makes the projected derivative equal to `-Im V'`. -/
theorem injOn_of_deriv_im_neg (hconv : Convex ℝ S)
    (hV : ∀ z ∈ S, DifferentiableAt ℂ V z)
    (hsign : ∀ z ∈ S, (deriv V z).im < 0) : InjOn V S := by
  intro x hx y hy heq
  by_contra hne
  let d := y - x
  have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let u : ℂ → ℂ := fun t => t * d + x
  have hu {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : u t ∈ S := by
    have h : u t = (1 - t) • x + t • y := by
      simp only [u, d, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [h]
    exact hconv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  let F : ℂ → ℂ := fun t => V (u t) / d * Complex.I
  let f : ℝ → ℝ := fun t => (F t).re
  have hf {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt f (-(deriv V (u t)).im) t := by
    have hu' : HasDerivAt u d (t : ℂ) := by
      simpa only [one_mul] using ((hasDerivAt_id' (t : ℂ)).mul_const d).add_const x
    have hF : HasDerivAt F (deriv V (u t) * Complex.I) (t : ℂ) := by
      have h := ((hV _ (hu ht)).hasDerivAt.comp (t : ℂ) hu').div_const d
      rw [mul_div_cancel_right₀ _ hd] at h
      exact h.mul_const Complex.I
    simpa only [Complex.mul_I_re] using hF.real_of_complex
  have hmono : StrictMonoOn f (Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun _ ht => (hf ht).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [(hf (interior_subset ht)).deriv]
    exact neg_pos.mpr (hsign _ (hu (interior_subset ht)))
  have hlt : f 0 < f 1 :=
    hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  exact hlt.ne (by simp [f, F, u, d, heq])

/-- A radius bound for the actual power series of the pressure in density.
The set `S` is the open contour interior. The larger set `U` may include a thin
access path, since the identity theorem requires only preconnectedness. -/
theorem radius_lt_of_repeatedFiber (P : FormalMultilinearSeries ℂ ℂ ℂ) {ρ : ℝ≥0∞}
    (hopen : IsOpen S) (hconv : Convex ℝ S) (hsub : S ⊆ U)
    (hU : IsPreconnected U) (hw : w ∈ U)
    (hg : AnalyticOnNhd ℂ g U) (hV : AnalyticOnNhd ℂ V U)
    (hmap : MapsTo g U (Metric.eball 0 ρ)) (hstart : P.sum ∘ g =ᶠ[𝓝 w] V)
    (hsign : ∀ z ∈ S, (deriv V z).im < 0) (hfiber : RepeatedFiber g S p) :
    P.radius < ρ := by
  apply lt_of_not_ge
  intro hR
  have hmap' : MapsTo g U (Metric.eball 0 P.radius) :=
    fun _ hz => Metric.eball_subset_eball hR (hmap hz)
  have hM := (P.hasFPowerSeriesOnBall (Metric.pos_of_mem_eball (hmap' hw))).analyticOnNhd
  have heq := (hM.comp hg hmap').eqOn_of_preconnected_of_eventuallyEq hV hU hw hstart
  have hinj := injOn_of_deriv_im_neg hconv
    (fun z hz => (hV z (hsub hz)).differentiableAt) hsign
  have hnz : ∀ z ∈ S, deriv V z ≠ 0 := by
    intro z hz hzero
    have h := hsign z hz
    rw [hzero, Complex.zero_im] at h
    exact lt_irrefl _ h
  have hp : p ∈ Metric.eball (0 : ℂ) P.radius := by
    rcases hfiber with ⟨x, hx, _, _, _, hxp, _⟩ | ⟨x, hx, hxp, _⟩
    · rw [← hxp]
      exact hmap' (hsub hx)
    · rw [← hxp]
      exact hmap' (hsub hx)
  exact no_factorization hopen hinj hnz hfiber (hM p hp).differentiableAt
    (fun _ hz => heq (hsub hz))

section Spectral

variable {z : ℂ} {y L : ℝ}

/-- The density kernel of the squared spectral measure on page 6. -/
noncomputable def kernel (z : ℂ) (y : ℝ) : ℂ := (y : ℂ) / ((y : ℂ) - z ^ 2)

lemma denominator_im (z : ℂ) (y : ℝ) :
    (((y : ℂ) - z ^ 2) * z).im = -(z.im * (3 * z.re ^ 2 - z.im ^ 2 - y)) := by
  simp only [pow_two, Complex.mul_im, Complex.mul_re, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma denominator_ne_zero (hz : 0 < z.im) (h : y < 3 * z.re ^ 2 - z.im ^ 2) :
    ((y : ℂ) - z ^ 2) * z ≠ 0 := by
  have hneg : (((y : ℂ) - z ^ 2) * z).im < 0 := by
    rw [denominator_im]
    exact neg_neg_of_pos (mul_pos hz (sub_pos.mpr h))
  intro heq
  rw [heq, Complex.zero_im] at hneg
  exact lt_irrefl _ hneg

theorem kernel_div_im (z : ℂ) (y : ℝ) :
    (kernel z y / z).im = y * z.im * (3 * z.re ^ 2 - z.im ^ 2 - y) /
      Complex.normSq (((y : ℂ) - z ^ 2) * z) := by
  rw [kernel, div_div, Complex.div_im, Complex.ofReal_im, Complex.ofReal_re, denominator_im]
  ring

theorem kernel_div_im_pos (hz : 0 < z.im) (hy : 0 < y)
    (h : y < 3 * z.re ^ 2 - z.im ^ 2) : 0 < (kernel z y / z).im := by
  rw [kernel_div_im]
  exact div_pos (mul_pos (mul_pos hy hz) (sub_pos.mpr h))
    (Complex.normSq_pos.mpr (denominator_ne_zero hz h))

/-- Strict positivity survives integration even if the measure has an atom at
zero. If the integral vanished, then the first moment would vanish as well. -/
theorem spectral_im_pos (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hmoment : 0 < ∫ y in Icc 0 L, y ∂μ)
    (hz : 0 < z.im) (h : L < 3 * z.re ^ 2 - z.im ^ 2) :
    0 < ((∫ y in Icc 0 L, kernel z y ∂μ) / z).im := by
  have hden : ∀ y ∈ Icc (0 : ℝ) L, (y : ℂ) - z ^ 2 ≠ 0 := by
    intro y hy heq
    exact denominator_ne_zero hz (hy.2.trans_lt h) (by rw [heq, zero_mul])
  have hc : ContinuousOn (kernel z) (Icc 0 L) :=
    Complex.continuous_ofReal.continuousOn.div₀
      (Complex.continuous_ofReal.sub continuous_const).continuousOn hden
  have hi : Integrable (kernel z) (μ.restrict (Icc 0 L)) := hc.integrableOn_Icc
  let f : ℝ → ℂ := fun y => kernel z y / z
  have hfi : Integrable f (μ.restrict (Icc 0 L)) := hi.div_const z
  have hmem : ∀ᵐ y ∂μ.restrict (Icc 0 L), y ∈ Icc 0 L := ae_restrict_mem measurableSet_Icc
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[μ.restrict (Icc 0 L)] (fun y => (f y).im) := by
    filter_upwards [hmem] with y hy
    change 0 ≤ (kernel z y / z).im
    rcases hy.1.eq_or_lt with hzero | hpos
    · rw [← hzero]
      simp [kernel]
    · exact (kernel_div_im_pos hz hpos (hy.2.trans_lt h)).le
  calc
    0 < ∫ y in Icc 0 L, (f y).im ∂μ := by
      refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) ?_
      intro hzero
      have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hfi.im).mp hzero.symm
      apply hmoment.ne'
      apply integral_eq_zero_of_ae
      filter_upwards [hmem, hae] with y hy heq
      change y = 0
      by_contra hy0
      exact (kernel_div_im_pos hz (lt_of_le_of_ne hy.1 (Ne.symm hy0))
        (hy.2.trans_lt h)).ne' heq
    _ = (∫ y in Icc 0 L, f y ∂μ).im := integral_im hfi
    _ = ((∫ y in Icc 0 L, kernel z y ∂μ) / z).im :=
      congrArg Complex.im (integral_div z (kernel z))

/-- Substituting the spectral identities into the preceding inequality gives
the sign needed by `radius_lt_of_repeatedFiber`. In the audit, `L = 4n`. -/
theorem deriv_im_neg_of_spectral (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hmoment : 0 < ∫ y in Icc 0 L, y ∂μ)
    (hz : 0 < z.im) (h : L < 3 * z.re ^ 2 - z.im ^ 2)
    (hg : g z = ∫ y in Icc 0 L, kernel z y ∂μ)
    (hV : HasDerivAt V (-(g z / z)) z) : (deriv V z).im < 0 := by
  rw [hV.deriv, hg, Complex.neg_im]
  exact neg_neg_of_pos (spectral_im_pos μ hmoment hz h)

end Spectral

end Virial.Pressure
