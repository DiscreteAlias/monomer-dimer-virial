import Virial.ImagesFour
import Virial.ParameterTiles

/-! Check the two real-axis branch cuts and the signs at the four
switches. A disk avoiding the origin with center in the right half-plane
misses the negative ray, even when it meets both coordinate axes. -/
namespace Virial.Rect
open Grid Grid.Records

def plus (v : Point) (r : ℕ) : Bool :=
  decide (0 < v.x ∨ (r:ℤ) < v.y ∨ v.y < -(r:ℤ))

def minus (v : Point) (r : ℕ) : Bool :=
  decide (v.x < 0 ∨ (r:ℤ) < v.y ∨ v.y < -(r:ℤ))

def cut (j lo hi : ℕ) (v : Point) (r : ℕ) : Bool :=
  match j with
  | 0 => plus v r
  | 1 => decide ((lo ≤ 16384 → minus v r = true) ∧ (16384 ≤ hi → plus v r = true) ∧
      (lo = 0 → (r:ℤ) < v.y) ∧ (lo ≤ 16384 → 16384 ≤ hi → v.y < -(r:ℤ)))
  | 2 => decide ((lo ≤ 16384 → plus v r = true) ∧ (16384 ≤ hi → minus v r = true) ∧
      (lo ≤ 16384 → 16384 ≤ hi → (r:ℤ) < v.y))
  | 3 => decide (minus v r = true ∧ (32768 ≤ hi → v.y < -(r:ℤ)))
  | _ => true

def row (p : Point) (t : Tile) (b : Box) : Bool :=
  let v := b.p.delta p
  decide ((b.r:ℤ)^2 < v.sq) && cut t.side t.lo t.hi v b.r

def scan (p : Point) : List ℕ → List Box → Bool
  | [], [] => true
  | a::l, b::k =>
    (decide ((tile a).side = 4) || row p (tile a) b) && scan p l k
  | _, _ => false

set_option maxRecDepth 40000
set_option maxHeartbeats 16000000

theorem cuts_ok : scan fourTest.target fourRows (fourImages.map unpack) = true := by
  decide +kernel

/-- Touching the forbidden ray is unsafe, even away from the origin.
The two midpoints require opposite imaginary signs on both incident rows. -/
theorem cut_controls :
    row ⟨0,0⟩ ⟨0,0,1⟩ ⟨⟨-3,1⟩,1⟩ = false ∧
    row ⟨0,0⟩ ⟨0,0,1⟩ ⟨⟨-3,2⟩,1⟩ = true ∧
    row ⟨0,0⟩ ⟨0,0,1⟩ ⟨⟨3,4⟩,5⟩ = false ∧
    cut 1 16383 16384 ⟨0,2⟩ 1 = false ∧ cut 1 16384 16385 ⟨0,2⟩ 1 = false ∧
    cut 2 16383 16384 ⟨0,-2⟩ 1 = false ∧ cut 2 16384 16385 ⟨0,-2⟩ 1 = false := by
  decide +kernel

theorem checked {p : Point} {b : ℕ → Box} {l : List ℕ} {a : ℕ}
    (hc : scan p l (l.map b) = true) (ha : a ∈ l) (hs : (tile a).side ≠ 4) :
    row p (tile a) (b a) = true := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons, scan, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    rcases List.mem_cons.mp ha with rfl|ht
    · exact hc.1.resolve_left hs
    exact ih hc.2 ht

end Virial.Rect
