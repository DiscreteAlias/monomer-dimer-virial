import Virial.Grid

/-! Componentwise Euclidean division gives the same centers as integer
floor division, including when a component is negative. -/
namespace Virial.Grid

def Point.round (x y : ℤ) : Point := ⟨x/Q,y/Q⟩
def Point.product (p q : Point) : Point :=
  round (p.x*q.x-p.y*q.y) (p.x*q.y+p.y*q.x)

theorem floor_error (x : ℤ) :
    |(x:ℝ) / Q^2 - ((x/(Q:ℤ) : ℤ):ℝ) / Q| ≤ 1/(Q:ℝ) := by
  have hQ := scale_pos
  have hp : (0:ℤ) < Q := by exact_mod_cast Q_pos
  have h : (x:ℝ) = (x % (Q:ℤ) : ℤ) + (Q:ℝ) * ((x/(Q:ℤ) : ℤ):ℝ) := by
    exact_mod_cast (Int.emod_add_mul_ediv x Q).symm
  have hm : (0:ℝ) ≤ (x % (Q:ℤ) : ℤ) := by
    exact_mod_cast Int.emod_nonneg x hp.ne'
  have hn : ((x % (Q:ℤ) : ℤ):ℝ) < Q := by
    exact_mod_cast Int.emod_lt_of_pos x hp
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem re_error (p q : Point) :
    |(p.center*q.center).re - (p.product q).center.re| ≤ 1/(Q:ℝ) := by
  have he : (p.center*q.center).re = ((p.x*q.x-p.y*q.y:ℤ):ℝ) / Q^2 := by
    simp [Point.center, Complex.mul_re, div_mul_div_comm, pow_two, sub_div]
  rw [he]
  exact floor_error _

theorem im_error (p q : Point) :
    |(p.center*q.center).im - (p.product q).center.im| ≤ 1/(Q:ℝ) := by
  have he : (p.center*q.center).im = ((p.x*q.y+p.y*q.x:ℤ):ℝ) / Q^2 := by
    simp [Point.center, Complex.mul_im, div_mul_div_comm, pow_two, add_div]
  rw [he]
  exact floor_error _

def Box.product (a b : Box) : Box :=
  ⟨a.p.product b.p, mul a.upper b.r + mul b.p.upper a.r + 2⟩

theorem Box.has.product {a b : Box} {z w : ℂ} (ha : a.has z) (hb : b.has w) :
    (a.product b).has (z*w) := by
  refine (Disks.product ha hb a.upper_ok b.p.upper_ok (re_error a.p b.p) (im_error a.p b.p)).trans ?_
  simp only [Box.product, add_val]
  refine add_le_add (add_le_add (mul_bound _ _) (mul_bound _ _)) ?_
  simp [val, div_eq_mul_inv]

theorem Box.has.sq {a : Box} {z : ℂ} (ha : a.has z) :
    ‖z‖^2 ≤ val (mul a.upper a.upper) := by
  rw [pow_two]
  exact (mul_self_le_mul_self (norm_nonneg z) ha.bound).trans (mul_bound _ _)

end Virial.Grid
