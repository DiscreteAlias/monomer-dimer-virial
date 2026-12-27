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

theorem rows_append (n : ℕ) (sharp : Bool) {a b : List ℕ}
    (ha : verifyRows n sharp a = true) (hb : verifyRows n sharp b = true) :
    verifyRows n sharp (a++b) = true := by
  simp only [verifyRows, List.all_append, Bool.and_eq_true] at *
  exact ⟨ha,hb⟩

theorem row_checked {n : ℕ} {sharp : Bool} {l : List ℕ} (ok : verifyRows n sharp l = true)
    {a : ℕ} (ha : a ∈ l) : (decode n a).check n sharp = true :=
  (List.all_eq_true.mp ok) a ha

end Virial.Grid
