import Virial.Multiplicity
import Virial.Pringsheim

/-!
# Joining the analytic and coefficient arguments

The radius obtained by the complex contour argument and the real coefficient
radius agree. The density and pressure hypotheses, the actual zero count and
positive-axis continuation are inputs to this theorem.
-/

open Set MeasureTheory Filter FormalMultilinearSeries
open scoped ENNReal Topology

namespace Virial.Pressure
open Virial.Signs

noncomputable section

/-- Extend the real coefficients to the complex plane. -/
def pressureSeries (m : ℕ → ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  ofScalars ℂ (fun k => (m k : ℂ))

theorem radius_complex_eq_real (m : ℕ → ℝ) :
    (pressureSeries m).radius = radiusOf m := by
  unfold pressureSeries radiusOf
  apply le_antisymm <;> apply FormalMultilinearSeries.radius_le_of_le <;>
    intro k <;> simp only [ofScalars_norm, Complex.norm_real, le_refl]

/-- Each sign has the claimed root limsup and exceeds every smaller
exponential rate above one along a strictly increasing subsequence. -/
def Growth (m : ℕ → ℝ) (L : ℝ) : Prop :=
  (limsup (fun k : ℕ => (max 0 (m k)) ^ (1 / (k : ℝ))) atTop = L) ∧
    ∀ q : ℝ, 1 < q → q < L → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, q ^ φ j < m (φ j)

theorem growth_of_rate {m : ℕ → ℝ} {L : ℝ} (h : HasRate m L) : Growth m L :=
  ⟨h.limsup_eq, fun q hq hqL => (h.lower q hq hqL).subsequence⟩

/-- The combined implication from the spectral, geometric, counting,
continuation and normalization hypotheses to all four growth conclusions. -/
theorem four_signs_of_contour {m a : ℕ → ℝ} {R ρ : ℝ}
    {S A : Set ℂ} {g V : ℂ → ℂ} {p w : ℂ}
    (hR : 0 < R) (hr : radiusOf m = ENNReal.ofReal R) (hρ : ρ ≤ 1)
    (hcontinue : Continues m R) (hid : CoefficientIdentity m a)
    (hopen : IsOpen S) (hconv : Convex ℝ S) (hb : Bornology.IsBounded S)
    (hA : IsPreconnected A) (hjoin : (closure S ∩ A).Nonempty) (hw : w ∈ A)
    (hg : AnalyticOnNhd ℂ g (closure S ∪ A)) (hV : AnalyticOnNhd ℂ V (closure S ∪ A))
    (hfront : MapsTo g (frontier S) (Metric.eball 0 (ENNReal.ofReal ρ)))
    (haccess : MapsTo g A (Metric.eball 0 (ENNReal.ofReal ρ)))
    (hstart : (pressureSeries m).sum ∘ g =ᶠ[𝓝 w] V)
    (μ : Measure ℝ) [IsFiniteMeasure μ] {L : ℝ}
    (hmoment : 0 < ∫ y in Icc 0 L, y ∂μ)
    (him : ∀ z ∈ S, 0 < z.im) (hbound : ∀ z ∈ S, L < 3 * z.re ^ 2 - z.im ^ 2)
    (hspec : ∀ z ∈ S, g z = ∫ y in Icc 0 L, kernel z y ∂μ)
    (hder : ∀ z ∈ S, HasDerivAt V (-(g z / z)) z)
    {s : Finset ℂ} (hs : ∀ x ∈ s, x ∈ S)
    (hcount : 2 ≤ ∑ x ∈ s, analyticOrderNatAt (fun z => g z - p) x) :
    R < ρ ∧ Growth m (1/R) ∧ Growth (-m) (1/R) ∧ Growth a (1/R) ∧ Growth (-a) (1/R) := by
  have h := radius_lt_of_contour (pressureSeries m) hopen hconv hb
    hA hjoin hw hg hV hfront haccess hstart μ hmoment him hbound hspec hder hs hcount
  rw [radius_complex_eq_real, hr] at h
  have hlt : R < ρ :=
    lt_of_not_ge fun hle => (not_lt_of_ge (ENNReal.ofReal_le_ofReal hle)) h
  obtain ⟨mp, mn, ap, an⟩ :=
    four_rates hR (hlt.trans_le hρ) hr hcontinue hid
  exact ⟨hlt, growth_of_rate mp, growth_of_rate mn, growth_of_rate ap, growth_of_rate an⟩

end
end Virial.Pressure
