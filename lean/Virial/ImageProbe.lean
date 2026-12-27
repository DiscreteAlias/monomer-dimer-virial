import Virial.ImageGrid
import Virial.DisksFour00
import Virial.DisksLift00
import Virial.DisksFive00

namespace Virial.Grid
set_option maxRecDepth 12000
set_option maxHeartbeats 16000000

theorem four_start : fourTest.check Records.fourPart00 = true := by decide +kernel
theorem lift_start : liftTest.check Records.liftPart00 = true := by decide +kernel
theorem five_start : fiveTest.check Records.fivePart00 = true := by decide +kernel

end Virial.Grid
