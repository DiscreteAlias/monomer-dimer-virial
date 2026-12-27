import Virial.TableData

namespace Virial.Certificate
open Crystal

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

def liftRows : List (List ℕ) :=
  [[0],
   [0],
   [5],
   [68],
   [952],
   [15165],
   [245430],
   [4212192]]

theorem lift_table :
    (List.range 8).map (fun j => row lift flat (base 3) (j+1)) = liftRows := by
  decide +kernel

theorem lift_collision : collision lift (base 3) 8 = 34302222 := by
  decide +kernel

/-- The length totals and the endpoint norm in units of the center degree. -/
theorem lift_summary :
    ((List.range 8).map (fun j => row lift flat (base 3) (j+1))).map List.sum =
      [0,0,5,68,952,15165,245430,4212192] ∧
    collision lift (base 3) 8 = 6 * 5717037 := by
  rw [lift_table, lift_collision]
  decide +kernel

end Virial.Certificate
