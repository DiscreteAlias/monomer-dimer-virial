import Virial.ImageGrid
import Virial.DisksFour00
import Virial.DisksLift00
import Virial.DisksFive00

namespace Virial.Grid
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

theorem four_start : fourTest.check Records.fourBlock000 = true := by decide +kernel
theorem lift_start : liftTest.check Records.liftBlock000 = true := by decide +kernel
theorem five_start : fiveTest.check Records.fiveBlock000 = true := by decide +kernel

end Virial.Grid
