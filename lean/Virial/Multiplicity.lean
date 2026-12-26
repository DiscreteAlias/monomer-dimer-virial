import Virial.Pressure
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Convex.PathConnected

/-!
# From a multiplicity count and boundary bounds to the radius bound

The contour and access estimates enter as strict bounds on the frontier and
on a preconnected set meeting the closed contour region. The remaining input
from the argument principle is a lower bound on a sum of analytic orders.
-/

open Set MeasureTheory
open scoped ENNReal Topology

namespace Virial.Pressure

variable {S A : Set ℂ} {g V : ℂ → ℂ} {p w : ℂ} {ρ : ℝ≥0∞}

/-- A sum of at least two finite vanishing orders yields two distinct points
of the fiber or a critical point. The finite set may contain extra points. -/
theorem repeatedFiber_of_order_sum (hg : AnalyticOnNhd ℂ g S)
    {s : Finset ℂ} (hs : ∀ x ∈ s, x ∈ S)
    (hcount : 2 ≤ ∑ x ∈ s, analyticOrderNatAt (fun z => g z - p) x) :
    RepeatedFiber g S p := by
  by_contra hnone
  obtain ⟨x, hx, hxn⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((lt_of_lt_of_le (by decide : (0 : ℕ) < 2) hcount).ne')
  have hxp : g x = p := by
      have heq := apply_eq_zero_of_analyticOrderNatAt_ne_zero hxn
      exact sub_eq_zero.mp heq
  have ha := hg x (hs x hx)
  have hd : deriv g x ≠ 0 := by
    intro hzero
    apply hnone
    refine Or.inr ⟨x, hs x hx, hxp, ?_⟩
    rw [← hzero]
    exact ha.differentiableAt.hasDerivAt
  have hxone : analyticOrderNatAt (fun z => g z - p) x = 1 := by
    rw [← hxp, analyticOrderNatAt, ha.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hd,
      ENat.toNat_one]
  have hrest : ∀ y ∈ s, y ≠ x → analyticOrderNatAt (fun z => g z - p) y = 0 := by
    intro y hy hne
    by_contra hyn
    have hyp : g y = p := by
      have heq := apply_eq_zero_of_analyticOrderNatAt_ne_zero hyn
      exact sub_eq_zero.mp heq
    exact hnone (Or.inl ⟨x, hs x hx, y, hs y hy, Ne.symm hne, hxp, hyp⟩)
  rw [Finset.sum_eq_single_of_mem x hx hrest, hxone] at hcount
  exact (by decide : ¬ (2 : ℕ) ≤ 1) hcount

/-- The maximum modulus principle extends a strict disk enclosure to the
whole closed region by taking an actual maximum on its frontier. -/
theorem mapsTo_eball_closure_of_frontier (hb : Bornology.IsBounded S)
    (hg : AnalyticOnNhd ℂ g (closure S))
    (hfront : MapsTo g (frontier S) (Metric.eball 0 ρ)) :
    MapsTo g (closure S) (Metric.eball 0 ρ) := by
  intro z hz
  have hne : S.Nonempty := closure_nonempty_iff.mp ⟨z, hz⟩
  obtain ⟨x, hx, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm hb hne
    hg.differentiableOn.diffContOnCl
  have hnorm : ‖g z‖ ≤ ‖g x‖ := hmax hz
  apply Metric.mem_eball.mpr
  refine lt_of_le_of_lt ?_ (Metric.mem_eball.mp (hfront hx))
  rw [edist_dist, edist_dist, dist_zero_right, dist_zero_right]
  exact ENNReal.ofReal_le_ofReal hnorm

/-- Conditional form of the contour argument on page 10. The set `A` connects
a point of agreement of the power series with the pressure to the contour.
The count is for the zeros of the actual density minus the target. -/
theorem radius_lt_of_contour (P : FormalMultilinearSeries ℂ ℂ ℂ)
    (hopen : IsOpen S) (hconv : Convex ℝ S) (hb : Bornology.IsBounded S)
    (hA : IsPreconnected A) (hjoin : (closure S ∩ A).Nonempty) (hw : w ∈ A)
    (hg : AnalyticOnNhd ℂ g (closure S ∪ A)) (hV : AnalyticOnNhd ℂ V (closure S ∪ A))
    (hfront : MapsTo g (frontier S) (Metric.eball 0 ρ))
    (haccess : MapsTo g A (Metric.eball 0 ρ)) (hstart : P.sum ∘ g =ᶠ[𝓝 w] V)
    (μ : Measure ℝ) [IsFiniteMeasure μ] {L : ℝ}
    (hmoment : 0 < ∫ y in Icc 0 L, y ∂μ)
    (him : ∀ z ∈ S, 0 < z.im) (hbound : ∀ z ∈ S, L < 3 * z.re ^ 2 - z.im ^ 2)
    (hspec : ∀ z ∈ S, g z = ∫ y in Icc 0 L, kernel z y ∂μ)
    (hder : ∀ z ∈ S, HasDerivAt V (-(g z / z)) z)
    {s : Finset ℂ} (hs : ∀ x ∈ s, x ∈ S)
    (hcount : 2 ≤ ∑ x ∈ s, analyticOrderNatAt (fun z => g z - p) x) :
    P.radius < ρ := by
  have hU := IsPreconnected.union' hjoin hconv.isPreconnected.closure hA
  have hsub : S ⊆ closure S ∪ A := subset_closure.trans subset_union_left
  have hclosed := mapsTo_eball_closure_of_frontier hb (hg.mono subset_union_left) hfront
  refine radius_lt_of_repeatedFiber P hopen hconv hsub hU (Or.inr hw) hg hV
    (hclosed.union haccess) hstart ?_ (repeatedFiber_of_order_sum (hg.mono hsub) hs hcount)
  intro z hz
  exact deriv_im_neg_of_spectral μ hmoment (him z hz) (hbound z hz) (hspec z hz) (hder z hz)

end Virial.Pressure
