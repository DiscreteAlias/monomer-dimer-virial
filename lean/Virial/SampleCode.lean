import Virial.TurnBounds

/-! Read an exact decimal record with 19 digits per field, from right
to left. The four low fields are the segment address, x, y and radius.
The remaining pairs give the real and negative imaginary proposals. -/
namespace Virial.Grid

def column (a i : ℕ) := a / 10^(19*i) % 10^19

def decode (n a : ℕ) : Sample :=
  ⟨⟨⟨column a 1, column a 2⟩, column a 3⟩,
    (List.range (2*n+1)).map fun j => ⟨column a (4+2*j), -(column a (5+2*j):ℤ)⟩⟩

/-- Coordinatewise ceilings in the same units as the disk checker. -/
def ceiling (n : ℕ) (sharp : Bool) : Rates :=
  if n = 4 then
    ⟨3433300984105708028, 592266748550039332, 10842719582254692584,
     82848214980215133, 86981046551299008, 33417984174432609, 58421019544537573⟩
  else if sharp then
    ⟨3083148410829355938, 689968353259414350, 13169853947840189626,
     132980268234027202, 149155748875114308, 65312697010846540, 123932415712019569⟩
  else
    ⟨3171303856181266374, 716593091462393287, 14599706711703177634,
     134493930191460331, 156571572069674094, 63887215827065572, 124215179801519065⟩

def within (a b : Rates) : Bool :=
  decide (a.Z ≤ b.Z ∧ a.A ≤ b.A ∧ a.P ≤ b.P ∧ a.O ≤ b.O ∧
    a.S ≤ b.S ∧ a.U ≤ b.U ∧ a.V ≤ b.V)

def verifyRows (n : ℕ) (sharp : Bool) (l : List ℕ) :=
  l.all fun a => (decode n a).check n sharp && within ((decode n a).rates n) (ceiling n sharp)

theorem rows_append (n : ℕ) (sharp : Bool) {a b : List ℕ}
    (ha : verifyRows n sharp a = true) (hb : verifyRows n sharp b = true) :
    verifyRows n sharp (a++b) = true := by
  simp only [verifyRows, List.all_append, Bool.and_eq_true] at *
  exact ⟨ha,hb⟩

theorem row_checked {n : ℕ} {sharp : Bool} {l : List ℕ} (ok : verifyRows n sharp l = true)
    {a : ℕ} (ha : a ∈ l) : (decode n a).check n sharp = true := by
  simp only [verifyRows, List.all_eq_true, Bool.and_eq_true] at ok
  exact (ok a ha).1

theorem row_limit {n : ℕ} {sharp : Bool} {l : List ℕ} (ok : verifyRows n sharp l = true)
    {a : ℕ} (ha : a ∈ l) : within ((decode n a).rates n) (ceiling n sharp) = true := by
  simp only [verifyRows, List.all_eq_true, Bool.and_eq_true] at ok
  exact (ok a ha).2

end Virial.Grid
