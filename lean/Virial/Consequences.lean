import Virial.Circle
import Virial.Pringsheim

/-!
# Joining the analytic and coefficient arguments

The radius obtained by the complex contour argument and the real coefficient
radius agree. The general contour theorem uses a zero count. For a circle the
comparison inequalities alone supply the repeated fiber.
-/

open Set MeasureTheory Filter FormalMultilinearSeries
open scoped ENNReal Topology ComplexConjugate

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

theorem four_signs_of_radius_bound {m a : ℕ → ℝ} {R ρ : ℝ}
    (hR : 0 < R) (hr : radiusOf m = ENNReal.ofReal R) (hρ : ρ ≤ 1)
    (hcontinue : Continues m R) (hid : CoefficientIdentity m a)
    (h : (pressureSeries m).radius < ENNReal.ofReal ρ) :
    R < ρ ∧ Growth m (1/R) ∧ Growth (-m) (1/R) ∧ Growth a (1/R) ∧ Growth (-a) (1/R) := by
  rw [radius_complex_eq_real, hr] at h
  have hlt : R < ρ :=
    lt_of_not_ge fun hle => (not_lt_of_ge (ENNReal.ofReal_le_ofReal hle)) h
  obtain ⟨mp, mn, ap, an⟩ :=
    four_rates hR (hlt.trans_le hρ) hr hcontinue hid
  exact ⟨hlt, growth_of_rate mp, growth_of_rate mn, growth_of_rate ap, growth_of_rate an⟩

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
  exact four_signs_of_radius_bound hR hr hρ hcontinue hid h

/-- The circular version needs no count of zeros as a separate input. -/
theorem four_signs_of_circle {m a : ℕ → ℝ} {R ρ L r : ℝ} {A : Set ℂ}
    {g V T : ℂ → ℂ} {p w c γ : ℂ} {E : ℂ → ℝ}
    (hR : 0 < R) (hradius : radiusOf m = ENNReal.ofReal R) (hρ : ρ ≤ 1)
    (hcontinue : Continues m R) (hid : CoefficientIdentity m a)
    (hr : 0 < r) (hx : 0 ≤ c.re - r) (hy : r < c.im)
    (hL : L < 3 * (c.re - r) ^ 2 - (c.im + r) ^ 2)
    (hA : IsPreconnected A) (hjoin : (Metric.closedBall c r ∩ A).Nonempty) (hw : w ∈ A)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall c r ∪ A))
    (hV : AnalyticOnNhd ℂ V (Metric.closedBall c r ∪ A))
    (herr : ∀ u : ℂ, ‖u‖ = 1 → ‖g (c + (r : ℂ) * u) - T u‖ ≤ E u)
    (hmargin : ∀ u : ℂ, ‖u‖ = 1 →
      0 < ((T u - p) * conj (γ * u ^ 2)).re - E u * ‖γ * u ^ 2‖)
    (hpeak : ∀ u : ℂ, ‖u‖ = 1 → ‖T u‖ + E u < ρ)
    (haccess : ∀ z ∈ A, ‖g z‖ < ρ) (hstart : (pressureSeries m).sum ∘ g =ᶠ[𝓝 w] V)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hmoment : 0 < ∫ y in Icc 0 L, y ∂μ)
    (hspec : ∀ z ∈ Metric.ball c r, g z = ∫ y in Icc 0 L, kernel z y ∂μ)
    (hder : ∀ z ∈ Metric.ball c r, HasDerivAt V (-(g z / z)) z) :
    R < ρ ∧ Growth m (1/R) ∧ Growth (-m) (1/R) ∧ Growth a (1/R) ∧ Growth (-a) (1/R) := by
  have h := radius_lt_of_circle (pressureSeries m) hr hx hy hL hA hjoin hw
    hg hV herr hmargin hpeak haccess hstart μ hmoment hspec hder
  exact four_signs_of_radius_bound hR hradius hρ hcontinue hid h

end
end Virial.Pressure
