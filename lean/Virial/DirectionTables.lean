import Virial.DirectionGrid
import Virial.LiftRefinement

/-! Use the refined lift certificate and the original degree-five
certificate. Each interval is paired with its image in order. -/
namespace Virial.Grid
open Records

set_option maxRecDepth 40000
set_option maxHeartbeats 24000000

theorem lift_directions :
    liftComparison.check liftTest.target 3 refinedRows (refinedImages.map unpack) = true := by
  decide +kernel

theorem five_directions :
    fiveComparison.check fiveTest.target 4 fiveRows (fiveImages.map unpack) = true := by
  decide +kernel

/-- The same test fails on the original lift list. -/
theorem lift_needs_refinement :
    liftComparison.check liftTest.target 3 liftRows (liftImages.map unpack) = false := by
  decide +kernel

end Virial.Grid
