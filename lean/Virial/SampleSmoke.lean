import Virial.DisksFour00
import Virial.DisksLift00
import Virial.DisksFive00

/-! Negative controls on the same first record as checks/reference.py.
Add one to the real part of exactly one proposed value at a time. -/
namespace Virial.Grid

def rejectChanges (n a : ℕ) : Bool :=
  [0,1,2*n].all fun i =>
    let changed := a + Q * 10^(19*(4+2*i))
    !((decode n changed).valid n)

theorem reject_four : rejectChanges 3 (Records.fourBlock000.headD 0) = true := by
  decide +kernel

theorem reject_lift : rejectChanges 3 (Records.liftBlock000.headD 0) = true := by
  decide +kernel

theorem reject_five : rejectChanges 4 (Records.fiveBlock000.headD 0) = true := by
  decide +kernel

theorem reject_zero : verifyRows 3 true [0] = false := by decide +kernel

end Virial.Grid
