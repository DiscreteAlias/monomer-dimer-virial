import Virial.ImageRecords

/-! A scalar-product test on the *original parameter disk*. On the
circle, (z-c)^2 is the unit direction squared times the positive
constant radius squared. This avoids interval division by the radius. -/
namespace Virial.Grid

def circleRadius : ℕ := 6*10^16

structure Comparison where
  x : ℤ
  y : ℤ
  factor : Point
  reserve : ℕ

def Comparison.origin (d : Comparison) := micro d.x d.y

def liftComparison : Comparison := ⟨2304846,159094,⟨Q,2*Q⟩,40000000000⟩
def fiveComparison : Comparison := ⟨2881293,211385,⟨0,Q⟩,6000000000000⟩

def Point.exactBox (p : Point) : Box := ⟨p,0⟩
def Box.reflect (b : Box) : Box := ⟨⟨b.p.x,-b.p.y⟩,b.r⟩

def Comparison.vector (d : Comparison) (z : Box) :=
  d.factor.exactBox.product (z.minus d.origin.exactBox).squared

def Comparison.cap (d : Comparison) :=
  mul d.factor.upper (mul circleRadius circleRadius)

def Comparison.score (d : Comparison) (p : Point) (z b : Box) : Box :=
  (b.p.exactBox.minus p.exactBox).product (d.vector z).reflect

/-- For the center term use a complex disk product. For the image
radius use the exact restriction to the circle to bound the norm. -/
def Comparison.test (d : Comparison) (p : Point) (z b : Box) : Bool :=
  let w := d.score p z b
  decide (((d.reserve + mul b.r d.cap + w.r : ℕ) : ℤ) < w.p.x)

def Comparison.check (d : Comparison) (p : Point) (n : ℕ) : List ℕ → List Box → Bool
  | [], [] => true
  | a::l, b::k =>
    (decide ((tile a).side = 4) || d.test p (decode n a).domain b) && check d p n l k
  | _, _ => false

end Virial.Grid
