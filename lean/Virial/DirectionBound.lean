import Virial.DirectionGrid
import Virial.ImageBound

/-! The disk test implies a strict directional inequality for *every*
point in the image disk when the parameter lies on the circle. -/
noncomputable section
namespace Virial.Grid
open scoped ComplexConjugate

theorem Point.has_center (p : Point) : p.exactBox.has p.center := by
  simp [Box.has, Point.exactBox]

theorem Box.has.reflect {b : Box} {x : ℂ} (h : b.has x) : b.reflect.has (conj x) := by
  have he : b.reflect.p.center = conj b.p.center := by
    apply Complex.ext <;> simp [Box.reflect, Point.center, neg_div]
  rw [Box.has, he, ← map_sub, Complex.norm_conj]
  exact h

theorem Box.has.left {b : Box} {x : ℂ} {m : ℕ} (h : b.has x)
    (hm : ((m+b.r : ℕ):ℤ) < b.p.x) : val m < x.re := by
  have h₁ : val (m+b.r) < b.p.center.re := by
    apply div_lt_div_of_pos_right _ scale_pos
    exact_mod_cast hm
  rw [add_val] at h₁
  have h₂ := (Complex.re_le_norm (b.p.center-x)).trans ((norm_sub_rev _ _).le.trans h)
  rw [Complex.sub_re] at h₂
  linarith

namespace Comparison

def gamma (d : Comparison) : ℂ := d.factor.center * (val circleRadius : ℂ)^2
def point (d : Comparison) (u : ℂ) : ℂ :=
  d.origin.center + (val circleRadius : ℂ)*u

variable {d : Comparison} {u x : ℂ} {z b : Box} {p : Point}

theorem vector_ok (hz : z.has (d.point u)) : (d.vector z).has (d.gamma*u^2) := by
  have hv := d.factor.has_center.product (hz.minus d.origin.has_center).squared
  rw [point, add_sub_cancel_left, mul_pow, ← mul_assoc] at hv
  exact hv

theorem cap_ok (d : Comparison) (hu : ‖u‖ = 1) : ‖d.gamma*u^2‖ ≤ val d.cap := by
  rw [gamma, norm_mul, norm_pow, hu, one_pow, mul_one, norm_mul, norm_pow,
    Complex.norm_of_nonneg (nn circleRadius), pow_two]
  exact mul_up d.factor.upper_ok (mul_bound _ _) (mul_nonneg (nn _) (nn _))

theorem center_margin (hz : z.has (d.point u)) (hu : ‖u‖ = 1) (ht : d.test p z b = true) :
    val d.reserve + val b.r * ‖d.gamma*u^2‖ <
      ((b.p.center-p.center)*conj (d.gamma*u^2)).re := by
  have h : (d.score p z b).has ((b.p.center-p.center)*conj (d.gamma*u^2)) :=
    (b.p.has_center.minus p.has_center).product (vector_ok hz).reflect
  have hl := h.left (m:=d.reserve + mul b.r d.cap) (of_decide_eq_true ht)
  rw [add_val] at hl
  exact lt_of_le_of_lt (add_le_add le_rfl (mul_up le_rfl (d.cap_ok hu) (norm_nonneg _))) hl

theorem directional (hz : z.has (d.point u)) (hu : ‖u‖ = 1) (ht : d.test p z b = true)
    (hx : b.has x) : val d.reserve < ((x-p.center)*conj (d.gamma*u^2)).re := by
  have hc := center_margin hz hu ht
  have he : ((b.p.center-x)*conj (d.gamma*u^2)).re ≤ val b.r * ‖d.gamma*u^2‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, norm_sub_rev]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  rw [show (x-p.center)*conj (d.gamma*u^2) =
    (b.p.center-p.center)*conj (d.gamma*u^2) - (b.p.center-x)*conj (d.gamma*u^2) by ring,
    Complex.sub_re]
  exact lt_sub_iff_add_lt.mpr (lt_of_le_of_lt (add_le_add le_rfl he) hc)

end Comparison
end Virial.Grid
