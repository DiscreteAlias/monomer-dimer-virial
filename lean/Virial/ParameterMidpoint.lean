import Virial.ParameterCurve

/-! Integer test for a disk around a piece midpoint. It permits at
most one grid unit of displacement in each coordinate. -/
namespace Virial.Grid

structure Fraction where
  num : Point
  den : ℕ

noncomputable def Fraction.value (f : Fraction) : ℂ :=
  ⟨(f.num.x:ℝ)/f.den, (f.num.y:ℝ)/f.den⟩

def direction (arcFlag : Bool) (a b : ℕ) : Fraction :=
  if arcFlag then ⟨⟨(b:ℤ)^2-(a:ℤ)^2, 2*a*b⟩, b^2+a^2⟩ else ⟨⟨a,0⟩,b⟩

theorem direction_pos (c : Bool) (a b : ℕ) (hb : 0 < b) : 0 < (direction c a b).den := by
  cases c <;> simp [direction] <;> positivity

theorem arc_rational (a b : ℕ) (hb : 0 < b) :
    arc ((a:ℝ)/b) = (direction true a b).value := by
  have hbr : 0 < (b:ℝ) := by exact_mod_cast hb
  rw [arc, div_eq_iff (bottom_ne _)]
  apply Complex.ext <;>
    simp [direction, Fraction.value, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im] <;>
    field_simp <;> ring

theorem rational (c : Bool) (a b : ℕ) (hb : 0 < b) :
    (if c then arc ((a:ℝ)/b) else (((a:ℝ)/b:ℝ):ℂ)) = (direction c a b).value := by
  cases c
  · apply Complex.ext <;> simp [direction, Fraction.value]
  exact arc_rational _ _ hb

def Curve.offset (s : Curve) (p : Point) (f : Fraction) : Point :=
  ⟨(s.start.x-p.x)*f.den + s.step.x*f.num.x - s.step.y*f.num.y,
   (s.start.y-p.y)*f.den + s.step.x*f.num.y + s.step.y*f.num.x⟩

def Curve.centered (s : Curve) (p : Point) (f : Fraction) : Bool :=
  decide (|(s.offset p f).x| ≤ (f.den:ℤ) ∧ |(s.offset p f).y| ≤ (f.den:ℤ))

theorem component {x : ℝ} {d : ℕ} {y : ℤ} (hd : 0 < d)
    (h : x * ((Q:ℝ)*d) = (y:ℝ)) (hy : |y| ≤ (d:ℤ)) :
    |x| ≤ 1/(Q:ℝ) := by
  have hp := scale_pos
  have hr : (0:ℝ) < d := by exact_mod_cast hd
  have hu : |(y:ℝ)| ≤ d := by exact_mod_cast hy
  rw [← h, abs_mul, abs_of_pos (mul_pos hp hr), ← mul_assoc] at hu
  rw [le_div_iff₀ hp]
  exact (mul_le_mul_iff_left₀ hr).mp (by rwa [one_mul])

theorem Curve.midpoint (s : Curve) (p : Point) (a b : ℕ) (hb : 0 < b)
    (h : s.centered p (direction s.circular a b) = true) :
    ‖s.atTime ((a:ℝ)/b) - p.center‖ ≤ val 2 := by
  let f := direction s.circular a b
  have hd : 0 < f.den := direction_pos _ _ _ hb
  have hr : (0:ℝ) < f.den := by exact_mod_cast hd
  have hq := scale_pos
  have hh : |(s.offset p f).x| ≤ (f.den:ℤ) ∧ |(s.offset p f).y| ≤ (f.den:ℤ) :=
    of_decide_eq_true h
  rw [atTime, rational _ _ _ hb]
  let w := s.start.center + s.step.center * f.value - p.center
  have hx : w.re * ((Q:ℝ) * f.den) = ((s.offset p f).x:ℝ) := by
    simp [w, Point.center, Fraction.value, offset]
    field_simp
    <;> ring
  have hy : w.im * ((Q:ℝ) * f.den) = ((s.offset p f).y:ℝ) := by
    simp [w, Point.center, Fraction.value, offset]
    field_simp
    <;> ring
  refine (Complex.norm_le_abs_re_add_abs_im w).trans
    ((add_le_add (component hd hx hh.1) (component hd hy hh.2)).trans_eq ?_)
  simp [val, ← add_div]
  <;> ring

end Virial.Grid
