import Virial.DirectionTables
import Virial.DirectionCover

/-! Unconditional circle comparisons for the two six-dimensional root
laws. No hypotheses on finite certificates or on g are required. -/
namespace Virial.Grid
open Crystal MeasureTheory Spectral Records

variable {μ : Measure ℝ}

open scoped Classical in
theorem lift_boundary {r : Port Hex.Index 3}
    {A : TreeSpace (Port Hex.Index 3) →L[ℂ] TreeSpace (Port Hex.Index 3)}
    (law : RootLaw Hex.wiring.graph r 3 A μ) :
    liftComparison.Boundary liftTest (g A) :=
  Comparison.boundary (d:=liftComparison) refined_chain refined_ok lift_directions
    (fun _ ha _ hz => refined_image law ha hz)

open scoped Classical in
theorem five_boundary {q : Color 4 → EuclideanSpace ℝ (Fin 6)} {r : Site q}
    {A : TreeSpace (Site q) →L[ℂ] TreeSpace (Site q)}
    (hq : Gram q) (law : RootLaw (graph q) r 4 A μ) :
    fiveComparison.Boundary fiveTest (g A) :=
  Comparison.boundary (d:=fiveComparison) five_chain fiveImages_ok five_directions
    (fun _ ha _ hz => five_image hq law ha hz)

end Virial.Grid
