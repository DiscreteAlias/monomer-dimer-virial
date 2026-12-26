import Virial.TableData

namespace Virial.Certificate
open Crystal

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

def fiveRows : List (List ℕ) :=
  [[0],
   [0],
   [42],
   [816],
   [23748],
   [716322],
   [23245902]]

theorem five_table :
    (List.range 7).map (fun j => row five flat (base 4) (j+1)) = fiveRows := by
  decide +kernel

theorem five_collision : collision five (base 4) 7 = 231881912 := by
  decide +kernel

/-- The length totals and the endpoint norm in units of the center degree. -/
theorem five_summary :
    ((List.range 7).map (fun j => row five flat (base 4) (j+1))).map List.sum =
      [0,0,42,816,23748,716322,23245902] ∧
    collision five (base 4) 7 = 8 * 28985239 := by
  rw [five_table, five_collision]
  decide +kernel

end Virial.Certificate
