import Virial.Crystal

/-!
# Integer coordinates for the twisted six-dimensional lift

The untilted endpoint (t = 0 in audit/dim26_hexref/proof.md) permits
integer Eisenstein arithmetic throughout. Physical lengths have a final
factor 1 / √2. A plane pair (a,b) denotes a + bω with ω² + ω + 1 = 0.
-/

namespace Virial.Hex

abbrev Plane := ℤ × ℤ
abbrev Triple := Plane × Plane × Plane
abbrev Phase := Fin 3
abbrev Label := Virial.Crystal.Color 3
abbrev Index := Phase × Triple
abbrev Site := Index × Bool × Label
abbrev Space := EuclideanSpace ℝ (Fin 6)

def sq (u : Plane) : ℤ := u.1 ^ 2 - u.1 * u.2 + u.2 ^ 2

def energy (z : Triple) : ℤ := sq z.1 + sq z.2.1 + sq z.2.2

def root (i : Phase) : Plane :=
  if i = 0 then (1,0) else if i = 1 then (0,1) else (-1,-1)

/-- Multiplication by 1 - ω. -/
def piMul : Plane →+ Plane where
  toFun u := (u.1 + u.2, 2*u.2 - u.1)
  map_zero' := by decide
  map_add' := by intros; ext <;> simp <;> ring

def lattice : Triple →+ Triple where
  toFun z := (piMul z.1, piMul z.2.1, piMul z.1 - piMul z.2.1 + 3 • z.2.2)
  map_zero' := by simp
  map_add' := by intros; ext <;> simp [smul_add] <;> abel

def stretch : Triple →+ Triple where
  toFun z := (3 • z.1, 3 • z.2.1, z.2.2)
  map_zero' := by simp
  map_add' := by intros; simp [smul_add]

def shift : Triple →+ Triple := stretch.comp lattice

def unPi (u : Plane) : Plane := ((2*u.1 - u.2)/3, (u.1 + u.2)/3)

def third (u : Plane) : Plane := (u.1 / 3, u.2 / 3)

def unLattice (z : Triple) : Triple :=
  (unPi z.1, unPi z.2.1, third (z.2.2 - z.1 + z.2.1))

def decode (z : Triple) : Triple := unLattice (third z.1, third z.2.1, z.2.2)

/-- Representatives reached by (A₀ B₀)^k, followed on white by B₀. -/
def rep (b : Bool) (k : Phase) : Triple :=
  let m := (k.val : ℤ)
  let y : Plane := if k = 0 then (0,0) else if k = 1 then (1,1) else (0,1)
  if b then ((m,0), (1-m,0), y - root k) else ((m,0), (-m,0), y)

def offset (i : Label) : Triple := if i.1 then (0, root i.2, 0) else (root i.2, 0, 0)

def motif (b : Bool) (k : Phase) (i : Label) : Triple :=
  stretch (rep b k) + if b then -(offset i) else offset i

def point (u : Site) : Triple := shift u.1.2 + motif u.2.1 u.1.1 u.2.2

/-- From a black center of phase k to its white neighbor of label i. -/
def jump (k : Phase) (i : Label) : Triple :=
  if i.1 then (0, root i.2, -root (k + i.2)) else (root i.2, 0, root (k + i.2))

def e₁ : Triple := ((1,0),(0,0),(0,0))
def e₂ : Triple := ((0,1),(0,0),(0,0))
def e₃ : Triple := ((0,0),(1,0),(0,0))
def e₄ : Triple := ((0,0),(0,1),(0,0))
def e₅ : Triple := ((0,0),(0,0),(1,0))
def e₆ : Triple := ((0,0),(0,0),(0,1))

theorem expand (z : Triple) :
    z = z.1.1 • e₁ + z.1.2 • e₂ + z.2.1.1 • e₃ + z.2.1.2 • e₄ +
      z.2.2.1 • e₅ + z.2.2.2 • e₆ := by
  ext <;> simp [e₁, e₂, e₃, e₄, e₅, e₆, zsmul_eq_mul]

end Virial.Hex
