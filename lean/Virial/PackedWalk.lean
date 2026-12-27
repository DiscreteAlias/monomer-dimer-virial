import Virial.Network

/-!
# Packed integer evaluation of finite nonbacktracking walks

Positions occupy slots of width stride. The optional turn variable lives
inside each slot. Rotations add the displacement of an edge modulo the
number of slots. All finite checks use kernel reduction on naturals.
-/
namespace Virial.Certificate
open Crystal

abbrev State := Bool × Fin 3
def start : State := (false,0)
def bits : ℕ := 40
def radix : ℕ := 1 <<< bits
def width (split : Bool) : ℕ := if split then 16 else 1

structure Code (n : ℕ) where
  slots : ℕ
  letters : List (Color n)
  next : State → Color n → State
  offset : State → Color n → ℕ

structure Mode where
  split : Bool
  seam : Bool
  joint : ℕ

def sharp : Mode := ⟨true,true,0⟩
def flat : Mode := ⟨false,false,0⟩
def square (h : ℕ) : Mode := ⟨false,false,h⟩

/-- Normalize the finite state before the next recursive call. -/
def select (f : State → ℕ) (s : State) : ℕ :=
  if s.1 then
    if s.2.val = 0 then f (true,0) else if s.2.val = 1 then f (true,1) else f (true,2)
  else
    if s.2.val = 0 then f (false,0) else if s.2.val = 1 then f (false,1) else f (false,2)

def turn {n : ℕ} (m : Mode) (i j : Color n) (x : ℕ) : ℕ :=
  if m.split && (i.1 != j.1) then x <<< bits else x

def rotate (size shift x : ℕ) : ℕ :=
  ((x &&& ((1 <<< (size-shift))-1)) <<< shift) + ((x >>> (size-shift)) &&& ((1 <<< shift)-1))

variable {n : ℕ} (c : Code n) (m : Mode) (a : Color n)

def spin (s : State) (i : Color n) (x : ℕ) :=
  rotate (bits * width m.split * c.slots) (bits * width m.split * c.offset s i) x

def value : ℕ → State → Color n → ℕ
  | 0, s, i => spin c m s i (if c.next s i = start ∧ (m.seam = false ∨ i ≠ a) then 1 else 0)
  | r+1, s, i => spin c m s i
    (c.letters.map fun j => if i = j ∧ m.joint ≠ r+1 then 0 else
      turn m i j (select (fun t => value r t j) (c.next s i))).sum

def field (x t : ℕ) := (x >>> (bits * t)) % radix

def row (h : ℕ) :=
  let x := value c m a (2*h-1) start a
  (List.range (if m.split then 2*h else 1)).map (field x)

def collision (h : ℕ) :=
  (c.letters.map fun i => field (value c (square h) a (2*h-1) start i) 0).sum

end Virial.Certificate
