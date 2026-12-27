import Virial.ImageLaw
import Virial.ImageTests
import Virial.ParameterCover
import Virial.ImagesFour
import Virial.ImagesLift
import Virial.ImagesFive

/-! Uniform density bounds along the four boundary pieces and the
finite access path. These are statements about the spectral g. -/
noncomputable section
namespace Virial.Grid
open Crystal Spectral MeasureTheory

variable {μ : Measure ℝ} {j : ℕ} {u : ℝ}

open scoped Classical in
theorem four_path {q : Color 3 → EuclideanSpace ℝ (Fin 4)} {r : Site q}
    {A : TreeSpace (Site q) →L[ℂ] TreeSpace (Site q)}
    (hq : Gram q) (law : RootLaw (graph q) r 3 A μ)
    (hj : j < 5) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    fourTest.safe j (g A ((fourCurve j).atTime u)) :=
  Test.on_path (g:=g A) four_chain Records.fourImages_ok.valid
    (fun _ ha _ hz => four_image hq law ha hz) hj hu

open scoped Classical in
theorem lift_path {r : Port Hex.Index 3}
    {A : TreeSpace (Port Hex.Index 3) →L[ℂ] TreeSpace (Port Hex.Index 3)}
    (law : RootLaw Hex.wiring.graph r 3 A μ)
    (hj : j < 5) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    liftTest.safe j (g A ((liftCurve j).atTime u)) :=
  Test.on_path (g:=g A) lift_chain Records.liftImages_ok.valid
    (fun _ ha _ hz => lift_image law ha hz) hj hu

open scoped Classical in
theorem five_path {q : Color 4 → EuclideanSpace ℝ (Fin 6)} {r : Site q}
    {A : TreeSpace (Site q) →L[ℂ] TreeSpace (Site q)}
    (hq : Gram q) (law : RootLaw (graph q) r 4 A μ)
    (hj : j < 5) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    fiveTest.safe j (g A ((fiveCurve j).atTime u)) :=
  Test.on_path (g:=g A) five_chain Records.fiveImages_ok.valid
    (fun _ ha _ hz => five_image hq law ha hz) hj hu

end Virial.Grid
