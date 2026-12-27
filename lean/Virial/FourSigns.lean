import Virial.ImageAccess
import Virial.RectangleDensity
import Virial.SignedThermodynamics

/-! Complete four-dimensional sign theorem with the same graph,
spectral law and physical series for both primitive placements. -/
noncomputable section
namespace Virial
open Spectral MeasureTheory
open scoped Classical

namespace Grid
open Crystal

theorem four_signs {q : Color 3 → EuclideanSpace ℝ (Fin 4)} {r : Site q}
    {A : TreeSpace (Site q) →L[ℂ] TreeSpace (Site q)}
    {μ : Measure ℝ} {m a : ℕ → ℝ}
    (hq : Gram q) (law : RootLaw (graph q) r 3 A μ)
    (ex : PhysicalSeries A μ (4*(3:ℕ)) ((3:ℕ)+1) m a) :
    FourSigns m a (9932/10000) := by
  obtain ⟨s,hs,hc⟩ := Rect.four_count hq law
  have ha := four_access hq law
  refine ex.four_signs_of_contour law (p:=Rect.target) (H:=8)
    (by norm_num) Rect.opened Rect.convex Rect.bounded
    ha.connected ⟨_,Rect.join,ha.start⟩ ?_ ?_ ha.bound (by norm_num) (by norm_num) ha.top
    ?_ (s:=s) (fun z hz => ((hs z).mp hz).1) hc.ge
  · rw [Rect.closed_region]
    exact Set.union_subset (fun _ h => Rect.upper h) ha.upper
  · rw [frontier, Rect.opened.interior_eq, Rect.closed_region]
    exact fun z hz => (Rect.boundary hq law z hz.1 hz.2).1
  intro z hz
  norm_num
  exact Rect.sector hz

end Grid
namespace Crystal

/-- Degree four in dimension four, strict virial radius below 0.9932. -/
theorem signs_four :
    ∃ (q : Color 3 → EuclideanSpace ℝ (Fin 4))
      (J : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)),
      Gram q ∧ (∀ i, J (q i) = q (Shear.flip i)) ∧
      Realization (graph q) (place q) (Apart q) (shifts q) 4 12 (3/2) (2 + Real.sqrt 2) ∧
      Primitive (place q) (shifts q) ∧
      Realization (graph q) (Shear.place q J) (Apart q) (Shear.shifts q J) 4 12 (3/2) 3 ∧
      Primitive (Shear.place q J) (Shear.shifts q J) ∧
      SignedThermodynamics (graph q) 3 (place q) (shifts q)
        (Shear.place q J) (Shear.shifts q J) (9932/10000) := by
  obtain ⟨q,J,hq,hj,h,hp,h',hp'⟩ := primitive_four
  have ht := Realization.thermodynamics (n:=3) h h' (by decide)
  exact ⟨q,J,hq,hj,h,hp,h',hp',ht.with_signs (fun _ _ _ _ _ law ex => Grid.four_signs hq law ex)⟩

end Crystal
end Virial
