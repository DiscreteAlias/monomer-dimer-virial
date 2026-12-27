import Virial.ImagePath
import Virial.Access

/-! Package the finite access hypotheses in the form used by
Spectral.VirialExpansion.extend_access. The initial point is retained
for the eventual join to the boundary. -/
noncomputable section
namespace Virial.Grid
open Crystal Spectral MeasureTheory Set

def Curve.segment (s : Curve) := s.atTime '' Icc (0:ℝ) 1

structure FiniteAccess (s : Curve) (f : ℂ → ℂ) (ρ : ℝ) : Prop where
  connected : IsPreconnected s.segment
  start : s.start.center ∈ s.segment
  upper : s.segment ⊆ {z : ℂ | 0 < z.im}
  bound : ∀ z ∈ s.segment, ‖f z‖ < ρ
  top : ∃ z ∈ s.segment, (8:ℝ) ≤ z.im

theorem line_access {s : Curve} {f : ℂ → ℂ} {ρ : ℝ} (h : s.circular = false)
    (hs : 0 < s.start.center.im ∧ 0 ≤ s.step.center.im ∧
      s.start.center.im + s.step.center.im = 8)
    (hb : ∀ u ∈ Icc (0:ℝ) 1, ‖f (s.atTime u)‖ < ρ) :
    FiniteAccess s f ρ := by
  have he (u : ℝ) : s.atTime u = s.start.center + s.step.center * (u:ℂ) := by
    simp [Curve.atTime, h]
  have hc : Continuous s.atTime := by
    rw [show s.atTime = (fun u : ℝ => s.start.center + s.step.center * (u:ℂ)) from funext he]
    exact continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  constructor
  · exact isPreconnected_Icc.image _ hc.continuousOn
  · exact ⟨0,left_mem_Icc.mpr zero_le_one,by simp [he]⟩
  · rintro _ ⟨u,hu,rfl⟩
    change 0 < (s.atTime u).im
    rw [he, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add]
    exact add_pos_of_pos_of_nonneg hs.1 (mul_nonneg hs.2.1 hu.1)
  · rintro _ ⟨u,hu,rfl⟩
    exact hb u hu
  refine ⟨s.atTime 1, ⟨1,right_mem_Icc.mpr zero_le_one,rfl⟩, ?_⟩
  simpa [he] using hs.2.2.ge

variable {μ : Measure ℝ}

open scoped Classical in
theorem four_access {q : Color 3 → EuclideanSpace ℝ (Fin 4)} {r : Site q}
    {A : TreeSpace (Site q) →L[ℂ] TreeSpace (Site q)}
    (hq : Gram q) (law : RootLaw (graph q) r 3 A μ) :
    FiniteAccess (fourCurve 4) (g A) (9932/10000) := by
  refine line_access rfl ?_ (fun u hu => ?_)
  · norm_num [fourCurve, micro, Point.center, Q]
  have he : val fourTest.cutoff = 9932/10000 := by norm_num [fourTest, spec, val, Q]
  rw [← he]
  exact (four_path hq law (j:=4) (by decide) hu).1

open scoped Classical in
theorem lift_access {r : Port Hex.Index 3}
    {A : TreeSpace (Port Hex.Index 3) →L[ℂ] TreeSpace (Port Hex.Index 3)}
    (law : RootLaw Hex.wiring.graph r 3 A μ) :
    FiniteAccess (liftCurve 4) (g A) (97/100) := by
  refine line_access rfl ?_ (fun u hu => ?_)
  · norm_num [liftCurve, roundCurve, micro, Point.center, Q]
  have he : val liftTest.cutoff = 97/100 := by norm_num [liftTest, spec, val, Q]
  rw [← he]
  exact (lift_path law (j:=4) (by decide) hu).1

open scoped Classical in
theorem five_access {q : Color 4 → EuclideanSpace ℝ (Fin 6)} {r : Site q}
    {A : TreeSpace (Site q) →L[ℂ] TreeSpace (Site q)}
    (hq : Gram q) (law : RootLaw (graph q) r 4 A μ) :
    FiniteAccess (fiveCurve 4) (g A) (94/100) := by
  refine line_access rfl ?_ (fun u hu => ?_)
  · norm_num [fiveCurve, roundCurve, micro, Point.center, Q]
  have he : val fiveTest.cutoff = 94/100 := by norm_num [fiveTest, spec, val, Q]
  rw [← he]
  exact (five_path hq law (j:=4) (by decide) hu).1

end Virial.Grid
