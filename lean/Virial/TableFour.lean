import Virial.TableData

namespace Virial.Certificate
open Crystal

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

def fourRows : List (List ℕ) :=
  [[0,0],
   [0,0,0,0],
   [2,0,0,12,6,12],
   [0,0,0,36,36,108,36,0],
   [10,0,0,288,432,1260,840,1464,366,0],
   [22,12,60,1296,2592,10764,10764,28020,14010,13200,2640,2700],
   [84,24,144,6684,16710,79164,105552,358248,268686,434100,173640,174672,29112,0],
   [320,180,1260,31584,94752,529884,883140,3588276,3588276,8077740,4846644,6846192,2282064,1572480,224640,0]]

theorem four_table :
    (List.range 8).map (fun j => row four sharp (base 3) (j+1)) = fourRows := by
  decide +kernel

theorem four_collision : collision four (base 3) 8 = 319256382 := by
  decide +kernel

/-- The length totals and the endpoint norm in units of the center degree. -/
theorem four_summary :
    ((List.range 8).map (fun j => row four sharp (base 3) (j+1))).map List.sum =
      [0,0,32,216,4660,86080,1646820,32567432] ∧
    collision four (base 3) 8 = 6 * 53209397 := by
  rw [four_table, four_collision]
  decide +kernel

end Virial.Certificate
