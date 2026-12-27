import Virial.SixBoundary
import Virial.CircleCriterion

/-! Radius and sign estimates at any root with its physical series.
There are no numerical, contour, or continuation hypotheses. -/
namespace Virial.Grid
open Crystal Spectral MeasureTheory

variable {μ : Measure ℝ} {m a : ℕ → ℝ}

open scoped Classical in
theorem lift_signs {r : Port Hex.Index 3}
    {A : TreeSpace (Port Hex.Index 3) →L[ℂ] TreeSpace (Port Hex.Index 3)}
    (law : RootLaw Hex.wiring.graph r 3 A μ)
    (ex : PhysicalSeries A μ (4*(3:ℕ)) ((3:ℕ)+1) m a) :
    FourSigns m a (97/100) := by
  refine Comparison.signs law ex (lift_boundary law) (lift_access law)
    ?_ (by norm_num) ?_ ?_ ?_ ?_
  · norm_num [liftTest, spec, val, Q]
  all_goals norm_num [Comparison.origin, liftComparison, micro, Point.center, val, Q, circleRadius]

open scoped Classical in
theorem five_signs {q : Color 4 → EuclideanSpace ℝ (Fin 6)} {r : Site q}
    {A : TreeSpace (Site q) →L[ℂ] TreeSpace (Site q)}
    (hq : Gram q) (law : RootLaw (graph q) r 4 A μ)
    (ex : PhysicalSeries A μ (4*(4:ℕ)) ((4:ℕ)+1) m a) :
    FourSigns m a (94/100) := by
  refine Comparison.signs law ex (five_boundary hq law) (five_access hq law)
    ?_ (by norm_num) ?_ ?_ ?_ ?_
  · norm_num [fiveTest, spec, val, Q]
  all_goals norm_num [Comparison.origin, fiveComparison, micro, Point.center, val, Q, circleRadius]

end Virial.Grid
