import Virial.Entropy

/-!
# Both ordinary coefficient sequences for one thermodynamic pressure

The physical density expansion and the entropy correction are defined
independently. A single theorem supplies their normalization, positive
radii and the coefficient relation used by the sign argument.
-/

noncomputable section
open Filter Set MeasureTheory FormalMultilinearSeries
open scoped ENNReal Topology

namespace Virial.Spectral
open Virial.Signs

/-- The correction is the analytic part after subtracting the elementary
entropy. Both low coefficients vanish in the degree normalization. -/
structure EntropyExpansion (μ : Measure ℝ) (B D : ℝ) (a : ℕ → ℝ) : Prop where
  zero : a 0 = 0
  one : a 1 = 0
  series : HasFPowerSeriesAt (correction μ B D) (ofScalars ℝ a) 0
  physical : ∀ᶠ p in 𝓝[>] (0 : ℝ),
    HasSum (fun k : ℕ => a k * p ^ k) (entropy μ B p - entropyBase D p)

variable {X : Type*} [DecidableEq X] {G : SimpleGraph X} [G.LocallyFinite]
  {n : ℕ} {r : X} {A : TreeSpace X →L[ℂ] TreeSpace X} {μ : Measure ℝ}
  {B D : ℝ} {m a : ℕ → ℝ}

theorem EntropyExpansion.radius_pos (h : EntropyExpansion μ B D a) : 0 < radiusOf a :=
  h.series.radius_pos

theorem EntropyExpansion.continues [IsProbabilityMeasure μ] (ex : EntropyExpansion μ B D a)
    (hm : 0 < ∫ y in Icc 0 B, y ∂μ) (h : FullRange μ B)
    {R : ℝ} (hR : 0 < R) (h1 : R < 1) (hr : ENNReal.ofReal R ≤ radiusOf a) :
    Continues a R :=
  continues_of_analytic ex.series (h.correction_analyticOn hm D) hR h1 hr

theorem EntropyExpansion.unique {b : ℕ → ℝ} (h : EntropyExpansion μ B D a)
    (h' : EntropyExpansion μ B D b) : a = b := by
  funext k
  have he := congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℝ => q.coeff k)
    (h.series.eq_formalMultilinearSeries h'.series)
  simpa only [coeff_ofScalars] using he

theorem entropy_expansion [IsProbabilityMeasure μ] (hm : 0 < ∫ y in Icc 0 B, y ∂μ)
    (hD : (∫ y in Icc 0 B, y ∂μ) = D) (h : FullRange μ B) :
    ∃ a, EntropyExpansion μ B D a := by
  obtain ⟨q, hq⟩ := correction_analytic hm D
  let a := q.coeff
  have hf : HasFPowerSeriesAt (correction μ B D) (ofScalars ℝ a) 0 := by
    apply hasFPowerSeriesAt_iff'.mpr
    simpa only [coeff_ofScalars, a] using hasFPowerSeriesAt_iff'.mp hq
  refine ⟨a, ?_, ?_, hf, ?_⟩
  · have he := hf.coeff_zero (fun _ => (1 : ℝ))
    simpa [ofScalars_apply_eq, correction, equationOfState, fugacity_zero hm, pressure_zero]
      using he
  · have he := hf.deriv.symm.trans (correction_deriv hm D).self_of_nhds
    simpa [ofScalars_apply_eq, slopeFactor_zero hm, hD] using he
  · filter_upwards [hf.eventually_hasSum.filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0)), self_mem_nhdsWithin,
      (gt_mem_nhds (show (0 : ℝ) < 1 from one_pos) : ∀ᶠ p in 𝓝 (0 : ℝ), p < 1).filter_mono
        nhdsWithin_le_nhds] with p hs hp h1
    obtain ⟨t, ht, rfl⟩ := h p hp h1
    rw [entropy_split hm ht, add_sub_cancel_left]
    simpa only [ofScalars_apply_eq, smul_eq_mul, zero_add] using hs

theorem VirialExpansion.coefficient_identity [IsProbabilityMeasure μ]
    (ex : VirialExpansion A μ B m) (hm : 0 < ∫ y in Icc 0 B, y ∂μ)
    (ha : EntropyExpansion μ B D a) :
    CoefficientIdentity m a ∧ m 0 = 0 ∧ m 1 = 1 / 2 := by
  obtain ⟨hi, h0, h1⟩ :=
    coefficient_identity_of_euler (ex.real_germ hm) ha.series (entropy_euler hm D)
  exact ⟨hi, h0.trans ha.zero, h1⟩

/-- The same two sequences are used at every possible radius and for
every subsequent contour comparison. -/
structure PhysicalSeries (A : TreeSpace X →L[ℂ] TreeSpace X) (μ : Measure ℝ)
    (B D : ℝ) (m a : ℕ → ℝ) : Prop where
  virial : VirialExpansion A μ B m
  range : FullRange μ B
  analytic : AnalyticOnNhd ℝ (equationOfState μ B) (Ico 0 1)
  real_germ : HasFPowerSeriesAt (equationOfState μ B) (ofScalars ℝ m) 0
  entropy : EntropyExpansion μ B D a
  normalization : m 0 = 0 ∧ m 1 = 1 / 2
  identity : CoefficientIdentity m a
  continues : ∀ {R : ℝ}, 0 < R → R < 1 → ENNReal.ofReal R ≤ radiusOf m → Continues m R

theorem RootLaw.physicalSeries (law : RootLaw G r n A μ)
    (hd : G.IsRegularOfDegree (n+1)) (hb : G.IsBipartite)
    (hs : ∀ y : X, ∃ e : G ≃g G, e r = y) :
    ∃ m a, PhysicalSeries A μ (4 * n) (n + 1) m a := by
  letI := law.probability
  have h := law.fullRange hd hb hs
  obtain ⟨m, ex⟩ := law.expansion
  obtain ⟨a, ha⟩ := entropy_expansion law.moment_pos law.moment h
  obtain ⟨hi, hnorm⟩ := ex.coefficient_identity law.moment_pos ha
  exact ⟨m, a, ex, h, h.equation_analytic law.moment_pos, ex.real_germ law.moment_pos,
    ha, hnorm, hi, fun hR h1 hr => ex.continues law.moment_pos h hR h1 hr⟩

end Virial.Spectral
