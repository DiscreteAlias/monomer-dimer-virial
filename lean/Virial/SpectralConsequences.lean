import Virial.RootLaw
import Virial.Consequences

/-!
# The contour and circle tests for the rooted path-tree law

The root law supplies the analytic functions, their differential identity
and the positive first moment. The comparisons on the boundary and access
set, agreement with the pressure germ, and the coefficient hypotheses
remain explicit.
-/

open Set MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate

namespace Virial.Spectral.RootLaw

open Virial.Signs Virial.Pressure

variable {X : Type*} [DecidableEq X] {G : SimpleGraph X} [G.LocallyFinite]
  {r : X} {n : ℕ} {A : TreeSpace X →L[ℂ] TreeSpace X} {μ : Measure ℝ}

theorem moment_pos (law : RootLaw G r n A μ) :
    0 < ∫ y in Icc 0 (4 * (n : ℝ)), y ∂μ := by
  rw [law.moment]
  positivity

/-- For a general contour the zero count is supplied on a finite subset
of the interior. Both analytic functions come from the root law. -/
theorem four_signs_of_contour (law : RootLaw G r n A μ)
    {m a : ℕ → ℝ} {R ρ : ℝ} {S D : Set ℂ} {p w : ℂ}
    (hR : 0 < R) (hr : radiusOf m = ENNReal.ofReal R) (hρ : ρ ≤ 1)
    (hcontinue : Continues m R) (hid : CoefficientIdentity m a)
    (hopen : IsOpen S) (hconv : Convex ℝ S) (hb : Bornology.IsBounded S)
    (hD : IsPreconnected D) (hjoin : (closure S ∩ D).Nonempty) (hw : w ∈ D)
    (hupper : closure S ∪ D ⊆ {z : ℂ | 0 < z.im})
    (hfront : MapsTo (g A) (frontier S) (Metric.eball 0 (ENNReal.ofReal ρ)))
    (haccess : MapsTo (g A) D (Metric.eball 0 (ENNReal.ofReal ρ)))
    (hstart : (pressureSeries m).sum ∘ g A =ᶠ[𝓝 w] V μ (4 * n))
    (hbound : ∀ z ∈ S, 4 * (n : ℝ) < 3 * z.re ^ 2 - z.im ^ 2)
    {s : Finset ℂ} (hs : ∀ x ∈ s, x ∈ S)
    (hcount : 2 ≤ ∑ x ∈ s, analyticOrderNatAt (fun z => g A z - p) x) :
    R < ρ ∧ Growth m (1/R) ∧ Growth (-m) (1/R) ∧ Growth a (1/R) ∧ Growth (-a) (1/R) := by
  letI := law.probability
  have him (z : ℂ) (hz : z ∈ S) : 0 < z.im := hupper (Or.inl (subset_closure hz))
  exact Pressure.four_signs_of_contour hR hr hρ hcontinue hid hopen hconv hb hD hjoin hw
    (law.analytic.1.mono hupper) (law.analytic.2.mono hupper) hfront haccess hstart
    μ law.moment_pos him hbound (fun z hz => law.transform z (him z hz))
    (fun z hz => law.derivative (him z hz)) hs hcount

/-- The circle's vertical clearance puts the entire closed disk in the
upper half-plane. The comparison inequalities supply the multiplicity. -/
theorem four_signs_of_circle (law : RootLaw G r n A μ)
    {m a : ℕ → ℝ} {R ρ b : ℝ} {D : Set ℂ}
    {T : ℂ → ℂ} {p w c γ : ℂ} {E : ℂ → ℝ}
    (hR : 0 < R) (hradius : radiusOf m = ENNReal.ofReal R) (hρ : ρ ≤ 1)
    (hcontinue : Continues m R) (hid : CoefficientIdentity m a)
    (hr : 0 < b) (hx : 0 ≤ c.re - b) (hy : b < c.im)
    (hL : 4 * (n : ℝ) < 3 * (c.re - b) ^ 2 - (c.im + b) ^ 2)
    (hD : IsPreconnected D) (hjoin : (Metric.closedBall c b ∩ D).Nonempty) (hw : w ∈ D)
    (hupper : D ⊆ {z : ℂ | 0 < z.im})
    (herr : ∀ u : ℂ, ‖u‖ = 1 → ‖g A (c + (b : ℂ) * u) - T u‖ ≤ E u)
    (hmargin : ∀ u : ℂ, ‖u‖ = 1 →
      0 < ((T u - p) * conj (γ * u ^ 2)).re - E u * ‖γ * u ^ 2‖)
    (hpeak : ∀ u : ℂ, ‖u‖ = 1 → ‖T u‖ + E u < ρ)
    (haccess : ∀ z ∈ D, ‖g A z‖ < ρ)
    (hstart : (pressureSeries m).sum ∘ g A =ᶠ[𝓝 w] V μ (4 * n)) :
    R < ρ ∧ Growth m (1/R) ∧ Growth (-m) (1/R) ∧ Growth a (1/R) ∧ Growth (-a) (1/R) := by
  letI := law.probability
  have hball : Metric.closedBall c b ⊆ {z : ℂ | 0 < z.im} := by
    intro z hz
    have hdist : ‖z - c‖ ≤ b := by
      rw [← dist_eq_norm]
      exact Metric.mem_closedBall.mp hz
    have him := (Complex.abs_im_le_norm (z - c)).trans hdist
    rw [Complex.sub_im, abs_le] at him
    change 0 < z.im
    linarith only [him.1, hy]
  have hdom := Set.union_subset hball hupper
  have him (z : ℂ) (hz : z ∈ Metric.ball c b) : 0 < z.im :=
    hball (Metric.ball_subset_closedBall hz)
  exact Pressure.four_signs_of_circle hR hradius hρ hcontinue hid hr hx hy hL hD hjoin hw
    (law.analytic.1.mono hdom) (law.analytic.2.mono hdom) herr hmargin hpeak haccess hstart
    μ law.moment_pos (fun z hz => law.transform z (him z hz))
    (fun z hz => law.derivative (him z hz))

end Virial.Spectral.RootLaw
