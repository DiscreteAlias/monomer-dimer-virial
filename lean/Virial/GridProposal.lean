import Virial.Grid

/-! The residual comparison after clearing all denominators. All
quantities inspected by the checker are integers. -/
namespace Virial.Grid
open Certificate.Fixed

def residual (p s c : Point) : Point :=
  ⟨p.x * (Q:ℤ)^2 + (s.x-c.x)*p.sq, -p.y * (Q:ℤ)^2 + (s.y-c.y)*p.sq⟩

def accepts (p s c : Point) : Bool :=
  decide (p.y < 0 ∧ (residual p s c).sq < ((eps:ℤ)*p.sq)^2)

def margin (a : Box) : ℤ := a.p.y - a.r - 2*(eps:ℤ)
def inflate (a : Box) (p : Point) : Box :=
  ⟨p, up ((-p.y).toNat * (eps + a.r)) (margin a).toNat⟩

theorem negative {p : Point} (h : p.y < 0) : p.center.im < 0 :=
  div_neg_of_neg_of_pos (by exact_mod_cast h : (p.y:ℝ) < 0) scale_pos

theorem residual_ok {p s c : Point} (h : accepts p s c = true) :
    ‖p.center⁻¹ + s.center - c.center‖ ≤ val eps := by
  obtain ⟨hy, hd⟩ := of_decide_eq_true h
  have hp : (0:ℝ) < p.sq := by
    rw [Point.sq_real]
    have : (p.y:ℝ) < 0 := by exact_mod_cast hy
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_neg this)
  have hq := scale_pos
  have hn : Complex.normSq p.center = (p.sq:ℝ)/(Q:ℝ)^2 := by
    rw [Complex.normSq_apply, Point.sq_real]
    simp only [Point.center, ← pow_two, div_pow, add_div]
  let w := p.center⁻¹ + s.center - c.center
  let D : ℝ := Q * (p.sq:ℝ)
  have hx : w.re * D = ((residual p s c).x:ℝ) := by
    simp only [w, Complex.sub_re, Complex.add_re, Complex.inv_re, hn]
    simp only [Point.center, residual, D]
    push_cast
    field_simp
    <;> ring
  have hi : w.im * D = ((residual p s c).y:ℝ) := by
    simp only [w, Complex.sub_im, Complex.add_im, Complex.inv_im, hn]
    simp only [Point.center, residual, D]
    push_cast
    field_simp
    <;> ring
  have hD : 0 < D := mul_pos hq hp
  apply le_of_sq_le_sq _ (nn eps)
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hD)).mp
  change ‖w‖^2 * D^2 ≤ _
  calc
    _ = (w.re*D)^2+(w.im*D)^2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    _ = ((residual p s c).sq:ℝ) := by rw [hx, hi, Point.sq_real]
    _ ≤ ((eps:ℝ)*p.sq)^2 := by exact_mod_cast hd.le
    _ = _ := by unfold D val; field_simp

theorem margin_eq (a : Box) :
    a.p.center.im - val a.r - 2 * val eps = (margin a:ℝ)/Q := by
  simp only [Point.center, val, margin]
  push_cast
  ring

theorem margin_pos {a : Box} (h : 0 < margin a) :
    0 < a.p.center.im - val a.r - 2 * val eps := by
  rw [margin_eq]
  exact div_pos (by exact_mod_cast h) scale_pos

theorem radius_bound {a : Box} {p : Point} (hm : 0 < margin a) (hy : p.y < 0) :
    (val a.r + val eps) / (a.p.center.im - val a.r - 2 * val eps) * (-p.center.im)
      ≤ val (inflate a p).r := by
  have hq := scale_pos
  have ht : 0 < (margin a).toNat := by omega
  have hu := div_le_div_of_nonneg_right
    (round_up ((-p.y).toNat * (eps + a.r)) _ ht) hq.le
  refine le_trans (le_of_eq ?_) hu
  have ha : ((margin a).toNat:ℝ) = (margin a:ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hm.le]
  have hb : ((-p.y).toNat:ℝ) = -(p.y:ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg]
  rw [margin_eq, Nat.cast_mul, ha, hb, Nat.cast_add]
  simp only [val, Point.center]
  have hp : (0:ℝ) < margin a := by exact_mod_cast hm
  field_simp
  <;> ring

end Virial.Grid
