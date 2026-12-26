import Virial.PackedWalk
import Virial.HexNetwork

/-! Integer projections used by the short table certificates. -/
namespace Virial.Certificate
open Crystal

def labels3 : List (Color 3) :=
  [(false,0),(false,1),(false,2),(true,0),(true,1),(true,2)]

def labels4 : List (Color 4) :=
  [(false,0),(false,1),(false,2),(false,3),(true,0),(true,1),(true,2),(true,3)]

def tri (x y : ℤ) (i : Fin 3) := if i = 0 then x else if i = 1 then y else -x-y

def tet (x y z : ℤ) (i : Fin 4) :=
  if i = 0 then x else if i = 1 then y else if i = 2 then z else -x-y-z

def f4 (i : Color 3) : ℤ := if i.1 then tri 2439 2164 i.2 else tri 1 265 i.2

def f5 (i : Color 4) : ℤ :=
  if i.1 then tet 49473 21708 32075 i.2 else tet 1 460 22465 i.2

def fh (k : Fin 3) (i : Color 3) : ℤ :=
  let z := tri 21007 42366 (k+i.2)
  if i.1 then tri 12636 18656 i.2 - z else tri 1 32242 i.2 + z

def signed (b : Bool) (x : ℤ) := if b then -x else x

def four : Code 3 where
  slots := 3563
  letters := labels3
  next s _ := (!s.1,s.2)
  offset s i := (signed s.1 (f4 i) % 3563).toNat

def five : Code 4 where
  slots := 52539
  letters := labels4
  next s _ := (!s.1,s.2)
  offset s i := (signed s.1 (f5 i) % 52539).toNat

def lift : Code 3 where
  slots := 42450
  letters := labels3
  next s i := (!s.1, Hex.phase s.1 s.2 i)
  offset s i := (signed s.1 (fh (if s.1 then Hex.phase true s.2 i else s.2) i) % 42450).toNat

end Virial.Certificate
