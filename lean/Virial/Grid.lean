import Virial.Disks
import Virial.ReturnRounding
import Mathlib.Data.Nat.Sqrt

/-! Integer units, rounded upper products and point disks. -/
namespace Virial.Grid
open Certificate.Fixed

def Q : ℕ := 10^18
def eps : ℕ := 10^7

theorem Q_pos : 0 < Q := by decide
theorem scale_pos : 0 < (Q : ℝ) := by exact_mod_cast Q_pos

noncomputable def val (a : ℕ) : ℝ := a / (Q:ℝ)
theorem nn (a : ℕ) : 0 ≤ val a := by unfold val; positivity
theorem add_val (a b : ℕ) : val (a+b) = val a + val b := by simp [val, add_div]
theorem multiple_val (n a : ℕ) : val (n*a) = n * val a := by
  simp only [val, Nat.cast_mul, mul_div_assoc]
@[simp] theorem val_Q : val Q = 1 := div_self scale_pos.ne'
@[simp] theorem val_zero : val 0 = 0 := by simp [val]
def mul (a b : ℕ) := up (a*b) Q
def ratio (a b : ℕ) := up (a*Q) b

theorem mul_bound (a b : ℕ) : val a * val b ≤ val (mul a b) := by
  rw [val, val, val, mul, div_mul_div_comm, ← div_div]
  exact div_le_div_of_nonneg_right (by simpa only [Nat.cast_mul] using round_up (a*b) Q Q_pos) scale_pos.le

theorem ratio_bound (a b : ℕ) (hb : 0 < b) : val a / val b ≤ val (ratio a b) := by
  have h := scale_pos
  have ht := div_le_div_of_nonneg_right (round_up (a*Q) b hb) h.le
  rw [Nat.cast_mul] at ht
  unfold ratio val
  exact le_trans (le_of_eq (by field_simp)) ht

structure Point where
  x : ℤ
  y : ℤ
  deriving DecidableEq

structure Box where
  p : Point
  r : ℕ
  deriving DecidableEq

def Point.plus (p q : Point) : Point := ⟨p.x+q.x,p.y+q.y⟩
def Point.times (p : Point) (m : ℕ) : Point := ⟨p.x*m,p.y*m⟩
def Point.sq (p : Point) := p.x^2 + p.y^2
def Point.upper (p : Point) := Nat.sqrt p.sq.toNat + 1

noncomputable def Point.center (p : Point) : ℂ := ⟨(p.x:ℝ)/Q, (p.y:ℝ)/Q⟩
def Box.has (a : Box) (z : ℂ) := ‖z-a.p.center‖ ≤ val a.r
def Box.upper (a : Box) := a.p.upper + a.r

theorem Point.center_plus (p q : Point) : (p.plus q).center = p.center + q.center := by
  apply Complex.ext <;> simp [center, plus, add_div]

theorem Point.center_times (p : Point) (m : ℕ) : (p.times m).center = (m:ℂ) * p.center := by
  apply Complex.ext <;> simp [center, times] <;> ring

theorem Point.sq_real (p : Point) :
    (p.sq:ℝ) = (p.x:ℝ)^2 + (p.y:ℝ)^2 := by simp [sq]

theorem Point.upper_ok (p : Point) : ‖p.center‖ ≤ val p.upper := by
  have h : p.sq ≤ (p.upper:ℤ)^2 := by
    have he : p.sq.toNat < p.upper^2 := Nat.lt_succ_sqrt' _
    have ht : (p.sq.toNat:ℤ) ≤ (p.upper:ℤ)^2 := by exact_mod_cast he.le
    exact le_trans (by omega : p.sq ≤ (p.sq.toNat:ℤ)) ht
  have hr : (p.x:ℝ)^2 + (p.y:ℝ)^2 ≤ (p.upper:ℝ)^2 := by
    rw [← p.sq_real]
    exact_mod_cast h
  apply le_of_sq_le_sq _ (nn _)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  change (p.x/(Q:ℝ)) * (p.x/(Q:ℝ)) + (p.y/(Q:ℝ)) * (p.y/(Q:ℝ)) ≤ _
  rw [← pow_two, ← pow_two, div_pow, div_pow, ← add_div, val, div_pow]
  exact div_le_div_of_nonneg_right hr (sq_nonneg _)

theorem Box.upper_ok (a : Box) : ‖a.p.center‖ + val a.r ≤ val a.upper := by
  rw [upper, add_val]
  exact add_le_add a.p.upper_ok le_rfl

theorem Box.has.bound {a : Box} {z : ℂ} (h : a.has z) : ‖z‖ ≤ val a.upper := by
  have ht := norm_add_le a.p.center (z-a.p.center)
  rw [add_sub_cancel] at ht
  exact ht.trans ((add_le_add le_rfl h).trans a.upper_ok)

def Box.zero : Box := ⟨⟨0,0⟩,0⟩
def Box.one : Box := ⟨⟨Q,0⟩,0⟩
def Box.plus (a b : Box) : Box := ⟨a.p.plus b.p, a.r+b.r⟩
def Box.times (a : Box) (m : ℕ) : Box := ⟨a.p.times m, m*a.r⟩

theorem has_zero : Box.zero.has 0 := by
  have h : Box.zero.p.center = 0 := by apply Complex.ext <;> simp [Box.zero, Point.center]
  simp [Box.has, h, nn]

theorem has_one : Box.one.has 1 := by
  have h : Box.one.p.center = 1 := by
    apply Complex.ext <;> simp [Box.one, Point.center, scale_pos.ne']
  simp [Box.has, h, nn]

variable {a b : Box} {z w : ℂ}

theorem Box.has.plus (ha : a.has z) (hb : b.has w) : (a.plus b).has (z+w) := by
  simp only [has, Box.plus, Point.center_plus, add_val]
  rw [show z+w-(a.p.center+b.p.center) = (z-a.p.center)+(w-b.p.center) by ring]
  exact (norm_add_le _ _).trans (add_le_add ha hb)

theorem Box.has.times (ha : a.has z) (m : ℕ) : (a.times m).has (m*z) := by
  simp only [has, Box.times, Point.center_times, multiple_val]
  rw [← mul_sub, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left ha (by positivity)

end Virial.Grid
