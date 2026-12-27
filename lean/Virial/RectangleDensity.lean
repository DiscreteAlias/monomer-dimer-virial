import Virial.RectangleCount
import Virial.RectangleCover

/-! The contour test for the *actual* four-dimensional density.
All winding and multiplicity conclusions are uniform in the root. -/
noncomputable section
namespace Virial.Rect
open Grid Spectral Crystal MeasureTheory
open scoped Classical

def target : ℂ := ⟨3495/10000,9/10⟩

theorem target_eq : fourTest.target.center = target := by
  apply Complex.ext <;> norm_num [fourTest, spec, Point.center, Q, target]

variable {q : Color 3 → EuclideanSpace ℝ (Fin 4)} {r : Site q}
  {A : TreeSpace (Site q) →L[ℂ] TreeSpace (Site q)} {μ : Measure ℝ}

theorem boundary (hq : Gram q) (law : RootLaw (graph q) r 3 A μ)
    (z : ℂ) (hz : z ∈ box) (hn : z ∉ inside) :
    ‖g A z‖ < 9932/10000 ∧ g A z - target ≠ 0 := by
  obtain ⟨j,hj,t,ht,rfl⟩ := perimeter hz hn
  have hp := four_path hq law (j:=j) (by omega) ht
  have hb : val fourTest.cutoff = 9932/10000 := by norm_num [fourTest,spec,val,Q]
  refine ⟨hp.1.trans_eq hb, ?_⟩
  rw [← target_eq]
  exact norm_pos_iff.mp ((nn _).trans_lt (hp.2 (by omega)))

theorem analytic (law : RootLaw (graph q) r 3 A μ) :
    AnalyticOnNhd ℂ (fun z => g A z - target) box := by
  intro z hz
  exact (law.analytic.1 z (upper hz)).sub analyticAt_const

theorem four_winding (hq : Gram q) (law : RootLaw (graph q) r 3 A μ) :
    Winds (fun z => g A z - target) 2 := by
  have h := two_turns (f:=g A) (fun _ ha _ hz => four_image hq law ha hz)
  rw [target_eq] at h
  exact h.winds (analytic law).continuousOn

theorem four_count (hq : Gram q) (law : RootLaw (graph q) r 3 A μ) :
    ∃ s : Finset ℂ, (∀ z, z ∈ s ↔ z ∈ inside ∧ g A z = target) ∧
      ∑ z ∈ s, analyticOrderNatAt (fun w => g A w - target) z = 2 := by
  obtain ⟨s,hs,hc⟩ := count (analytic law) (fun z hz hn => (boundary hq law z hz hn).2)
    (four_winding hq law)
  exact ⟨s,fun z => by simpa only [sub_eq_zero] using hs z,hc⟩

end Virial.Rect
