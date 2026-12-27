import Virial.CostGrid
import Virial.ParameterTiles
import Virial.FixedReturn

/-! Evaluate the density disks on the very same records used to prove
parameter coverage. The address selects the access trial on piece 4. -/
namespace Virial.Grid
open Certificate

def Sample.image (s : Sample) (bound : ℕ) : Box :=
  let root := s.box 0
  let ref := Box.one.minus (s.domain.product root)
  ⟨ref.p, ref.r + mul (mul s.domain.upper root.norm2) bound⟩

def Sample.sharpSum (s : Sample) (P W W' : ℕ) :=
  let a := usual s.domain (s.box 1)
  let b := exceptional s.domain (s.box 1)
  mul (b.v + mul (P-Q) a.v) W + mul (mul P b.c) W'

def Sample.coarseSum (s : Sample) (t : Trial) (n : ℕ) (access : Bool) (P W : ℕ) :=
  mul (mul P (coarseCost s.domain (s.box 1) t n access)) W

def fourImage (a : ℕ) : Box :=
  let s := decode 3 a
  let r := s.rates 3
  let W := fun x y => Fixed.total 3 8 319256382 sharp fourRows x y Q
  s.image (s.sharpSum r.P (W r.O r.S) (W r.U r.V))

def liftImage (a : ℕ) : Box :=
  let s := decode 3 a
  let r := s.rates 3
  let W := Fixed.total 3 8 34302222 flat liftRows r.O r.S Q
  s.image (s.coarseSum hexTrial 3 (decide ((tile a).side = 4)) r.P W)

def fiveImage (a : ℕ) : Box :=
  let s := decode 4 a
  let r := s.rates 4
  let W := Fixed.total 4 7 231881912 flat fiveRows r.O r.S Q
  s.image (s.coarseSum pentTrial 4 (decide ((tile a).side = 4)) r.P W)

structure Test where
  image : ℕ → Box
  target : Point
  cutoff : ℕ
  gap : ℕ

def spec (f : ℕ → Box) (x y b d : ℕ) : Test :=
  ⟨f, ⟨x*10^14, y*10^14⟩, b*10^14, d*10^14⟩

def fourTest := spec fourImage 3495 9000 9932 15
def liftTest := spec liftImage 3463 8914 9700 1
def fiveTest := spec fiveImage 1685 8977 9400 1

def Point.delta (p q : Point) : Point := ⟨p.x-q.x,p.y-q.y⟩

def Test.passes (e : Test) (a : ℕ) (b : Box) : Bool :=
  decide (b.upper < e.cutoff) &&
    (decide ((tile a).side = 4) ||
     decide (((b.r+e.gap:ℕ):ℤ)^2 < (b.p.delta e.target).sq))

def Test.accept (e : Test) (a : ℕ) := e.passes a (e.image a)

def Test.check (e : Test) (l : List ℕ) := l.all e.accept

end Virial.Grid
