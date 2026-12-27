import Virial.GridProduct
import Virial.ReferenceCheck

/-! Integer formulas for the two trial levels of checks/error.py.
All coordinates, radii and upper bounds are in units of 1/Q. -/
namespace Virial.Grid

def Box.minus (a b : Box) : Box := ⟨⟨a.p.x-b.p.x,a.p.y-b.p.y⟩, a.r+b.r⟩
def Box.loY (a : Box) := a.p.y.toNat - a.r
def Box.hiY (a : Box) := a.p.y.toNat + a.r
def Box.invHi (a : Box) := ratio Q (2*a.loY)
def Box.invLo (a : Box) := (Q*Q)/(2*a.hiY)
def Box.shift (a : Box) : Box :=
  let m := (a.invHi + a.invLo)/2
  ⟨⟨0,m⟩, a.invHi-m⟩

def Box.norm2 (a : Box) := mul a.upper a.upper
def Box.squared (a : Box) := a.product a

def milli (x y : ℤ) : Box := ⟨⟨x*10^15,y*10^15⟩,0⟩

structure Trial where
  a : Box
  b : Box

def rectTrial : Trial := ⟨milli 420 (-100), milli 100 (-50)⟩
def hexTrial : Trial := ⟨milli 380 (-110), milli 74 (-107)⟩
def pentTrial : Trial := ⟨milli 350 (-140), milli 64 (-58)⟩

structure Cost where
  c : ℕ
  v : ℕ

def Cost.size (x : Cost) := x.c + x.v
def Cost.join (x y : Cost) : Cost := ⟨max x.c y.c, max x.v y.v⟩

def absent (z h : Box) : Cost :=
  ⟨(h.plus (z.shift.product h.squared)).upper, mul z.invHi h.norm2⟩

def localCost (z h : Box) (t : Trial) (k T : ℕ) : Cost :=
  let p := h.minus t.a
  let r := ((z.product t.a).minus Box.one).minus (t.b.times k)
  let w := (z.product t.b).minus t.a
  let base := (p.plus (t.a.product r)).plus ((t.b.product w).times k)
  let squares := ((p.squared.plus r.squared).plus (w.squared.times k)).plus
    (t.b.squared.times (k*T))
  ⟨(base.plus (z.shift.product squares)).upper,
    mul z.invHi (p.norm2 + r.norm2 + k*w.norm2 + k*T*t.b.norm2)⟩

def usual (z h : Box) : Cost :=
  let f := localCost z h rectTrial
  (absent z h).join ((f 0 2).join ((f 1 2).join (f 2 2)))

def exceptional (z h : Box) : Cost :=
  (usual z h).join ((localCost z h rectTrial 2 3).join (localCost z h rectTrial 3 2))

/-- Maximize the sum for each individual case in the two coarse bounds. -/
def joint (z h : Box) (t : Trial) (n : ℕ) : ℕ → ℕ
  | 0 => max (absent z h).size (localCost z h t 0 n).size
  | k+1 => max (joint z h t n k) (localCost z h t (k+1) n).size

def simple (z h : Box) := h.upper + ratio (Q+h.norm2) z.loY

def coarseCost (z h : Box) (t : Trial) (n : ℕ) (access : Bool) :=
  if access then simple z h else joint z h t n n

end Virial.Grid
