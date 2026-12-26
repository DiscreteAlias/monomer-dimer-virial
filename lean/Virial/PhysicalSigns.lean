import Virial.Access
import Virial.PhysicalSeries

/-!
# From finite contour tests to signs of the physical coefficients

Only the finite access segment and the contour data need certification.
The first moment controls the remaining half-plane. A strict radius
bound supplies a finite real radius before continuation is invoked.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ComplexConjugate

namespace Virial.Spectral

open Virial.Pressure Virial.Signs

/-- Both signs in both sequences have the same exponential growth rate.
The actual radius is an output of the comparison. -/
def FourSigns (m a : ℕ → ℝ) (ρ : ℝ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ R < ρ ∧ radiusOf m = ENNReal.ofReal R ∧
    Growth m (1/R) ∧ Growth (-m) (1/R) ∧ Growth a (1/R) ∧ Growth (-a) (1/R)

namespace PhysicalSeries

variable {X : Type*} [DecidableEq X] {G : SimpleGraph X} [G.LocallyFinite]
  {n : ℕ} {r : X} {A : TreeSpace X →L[ℂ] TreeSpace X} {μ : Measure ℝ}
  {m a : ℕ → ℝ} {ρ H : ℝ} {D : Set ℂ}

theorem four_signs_of_radius_bound {B d : ℝ} (ex : PhysicalSeries A μ B d m a)
    (hρ : ρ ≤ 1) (hb : (pressureSeries m).radius < ENNReal.ofReal ρ) :
    FourSigns m a ρ := by
  have h := hb
  rw [radius_complex_eq_real] at h
  have hf := h.trans ENNReal.ofReal_lt_top
  let R := (radiusOf m).toReal
  have hR : 0 < R := ENNReal.toReal_pos_iff.mpr ⟨ex.virial.radius_pos, hf⟩
  have hr : radiusOf m = ENNReal.ofReal R := (ENNReal.ofReal_toReal hf.ne).symm
  rw [hr] at h
  have hlt := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR.le).mp h
  have hc := ex.continues hR (hlt.trans_le hρ) hr.ge
  exact ⟨R, hR, hlt, hr, (Pressure.four_signs_of_radius_bound hR hr hρ hc ex.identity hb).2⟩

private lemma mem_disk {z : ℂ} (h : ‖z‖ < ρ) :
    z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal ρ) := by
  rw [Metric.mem_eball, edist_dist, dist_zero_right]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).mpr h

theorem four_signs_of_contour (ex : PhysicalSeries A μ (4 * n) (n + 1) m a)
    (law : RootLaw G r n A μ) {S : Set ℂ} {p : ℂ}
    (hρ : ρ ≤ 1) (hopen : IsOpen S) (hconv : Convex ℝ S) (hb : Bornology.IsBounded S)
    (hD : IsPreconnected D) (hjoin : (closure S ∩ D).Nonempty)
    (hupper : closure S ∪ D ⊆ {z : ℂ | 0 < z.im})
    (hfront : ∀ z ∈ frontier S, ‖g A z‖ < ρ)
    (haccess : ∀ z ∈ D, ‖g A z‖ < ρ)
    (hH : 0 < H) (hhigh : ((n : ℝ) + 1) / H ^ 2 < ρ) (htop : ∃ z ∈ D, H ≤ z.im)
    (hbound : ∀ z ∈ S, 4 * (n : ℝ) < 3 * z.re ^ 2 - z.im ^ 2)
    {s : Finset ℂ} (hs : ∀ x ∈ s, x ∈ S)
    (hcount : 2 ≤ ∑ x ∈ s, analyticOrderNatAt (fun z => g A z - p) x) :
    FourSigns m a ρ := by
  letI := law.probability
  obtain ⟨U, w, hsub, hU, hw, hup, hacc, hstart⟩ :=
    ex.virial.extend_access law hD (subset_union_right.trans hupper) haccess hH hhigh htop
  obtain ⟨v, hv, hv'⟩ := hjoin
  have hj : (closure S ∩ U).Nonempty := ⟨v, hv, hsub hv'⟩
  have hdom := Set.union_subset (subset_union_left.trans hupper) hup
  have him (z : ℂ) (hz : z ∈ S) : 0 < z.im := hupper (Or.inl (subset_closure hz))
  apply ex.four_signs_of_radius_bound hρ
  exact radius_lt_of_contour (pressureSeries m) hopen hconv hb hU hj hw
    (law.analytic.1.mono hdom) (law.analytic.2.mono hdom)
    (fun z hz => mem_disk (hfront z hz)) (fun z hz => mem_disk (hacc z hz)) hstart
    μ law.moment_pos him hbound (fun z hz => law.transform z (him z hz))
    (fun z hz => law.derivative (him z hz)) hs hcount

theorem four_signs_of_circle (ex : PhysicalSeries A μ (4 * n) (n + 1) m a)
    (law : RootLaw G r n A μ) {b : ℝ} {T : ℂ → ℂ} {p c γ : ℂ} {E : ℂ → ℝ}
    (hρ : ρ ≤ 1) (hr : 0 < b) (hx : 0 ≤ c.re - b) (hy : b < c.im)
    (hL : 4 * (n : ℝ) < 3 * (c.re - b) ^ 2 - (c.im + b) ^ 2)
    (hD : IsPreconnected D) (hjoin : (Metric.closedBall c b ∩ D).Nonempty)
    (hupper : D ⊆ {z : ℂ | 0 < z.im})
    (herr : ∀ u : ℂ, ‖u‖ = 1 → ‖g A (c + (b : ℂ) * u) - T u‖ ≤ E u)
    (hmargin : ∀ u : ℂ, ‖u‖ = 1 →
      0 < ((T u - p) * conj (γ * u ^ 2)).re - E u * ‖γ * u ^ 2‖)
    (hpeak : ∀ u : ℂ, ‖u‖ = 1 → ‖T u‖ + E u < ρ)
    (haccess : ∀ z ∈ D, ‖g A z‖ < ρ)
    (hH : 0 < H) (hhigh : ((n : ℝ) + 1) / H ^ 2 < ρ) (htop : ∃ z ∈ D, H ≤ z.im) :
    FourSigns m a ρ := by
  letI := law.probability
  obtain ⟨U, w, hsub, hU, hw, hup, hacc, hstart⟩ :=
    ex.virial.extend_access law hD hupper haccess hH hhigh htop
  obtain ⟨v, hv, hv'⟩ := hjoin
  have hj : (Metric.closedBall c b ∩ U).Nonempty := ⟨v, hv, hsub hv'⟩
  have hball : Metric.closedBall c b ⊆ {z : ℂ | 0 < z.im} := by
    intro z hz
    have hdist : ‖z - c‖ ≤ b := by
      rw [← dist_eq_norm]
      exact Metric.mem_closedBall.mp hz
    have him := (Complex.abs_im_le_norm (z - c)).trans hdist
    rw [Complex.sub_im, abs_le] at him
    change 0 < z.im
    linarith only [him.1, hy]
  have hdom := Set.union_subset hball hup
  have him (z : ℂ) (hz : z ∈ Metric.ball c b) : 0 < z.im :=
    hball (Metric.ball_subset_closedBall hz)
  apply ex.four_signs_of_radius_bound hρ
  exact radius_lt_of_circle (pressureSeries m) hr hx hy hL hU hj hw
    (law.analytic.1.mono hdom) (law.analytic.2.mono hdom) herr hmargin hpeak hacc hstart
    μ law.moment_pos (fun z hz => law.transform z (him z hz))
    (fun z hz => law.derivative (him z hz))

end PhysicalSeries
end Virial.Spectral
