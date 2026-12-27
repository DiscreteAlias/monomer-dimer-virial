import Virial.TurnBounds

/-! Read an exact decimal record with 19 digits per field, from right
to left. The four low fields are the segment address, x, y and radius.
The remaining pairs give the real and negative imaginary proposals. -/
namespace Virial.Grid

def column (a i : ℕ) := a / 10^(19*i) % 10^19

def decode (n a : ℕ) : Sample :=
  ⟨⟨⟨column a 1, column a 2⟩, column a 3⟩,
    (List.range (2*n+1)).map fun j => ⟨column a (4+2*j), -(column a (5+2*j):ℤ)⟩⟩

def verifyRows (n : ℕ) (sharp : Bool) (l : List ℕ) :=
  l.all fun a => (decode n a).check n sharp

end Virial.Grid
