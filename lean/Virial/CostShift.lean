import Virial.CostGrid

/-! Enclose i/(2 Im z) with both ends rounded outwards. -/
namespace Virial.Grid
variable {a b : Box} {z w : ℂ}

theorem Point.center_delta_raw (p q : Point) :
    (Point.mk (p.x-q.x) (p.y-q.y)).center = p.center-q.center := by
  apply Complex.ext <;> simp [Point.center, sub_div]

theorem Box.has.minus (ha : a.has z) (hb : b.has w) : (a.minus b).has (z-w) := by
  simp only [has, Box.minus, Point.center_delta_raw, add_val]
  rw [show z-w-(a.p.center-b.p.center) = (z-a.p.center)-(w-b.p.center) by ring]
  exact (norm_sub_le _ _).trans (add_le_add ha hb)

theorem Box.has.squared (ha : a.has z) : a.squared.has (z^2) := by
  rw [pow_two]
  exact ha.product ha

theorem Box.has.height (ha : a.has z) (hm : 0 < margin a) :
    0 < a.loY ∧ val a.loY ≤ z.im ∧ z.im ≤ val a.hiY := by
  unfold margin at hm
  have he : a.p.center.im = val a.p.y.toNat := by
    change (a.p.y:ℝ)/Q = _
    have hi : (a.p.y.toNat:ℝ) = (a.p.y:ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [val, hi]
  have hp : a.r < a.p.y.toNat := by omega
  have hd : |(z-a.p.center).im| ≤ val a.r := (Complex.abs_im_le_norm _).trans ha
  rw [Complex.sub_im, he, abs_le] at hd
  have hu : val a.loY + val a.r = val a.p.y.toNat := by
    rw [← add_val, Box.loY, Nat.sub_add_cancel hp.le]
  rw [Box.hiY, add_val]
  exact ⟨Nat.sub_pos_of_lt hp, by linarith, by linarith⟩

theorem val_pos {n : ℕ} (h : 0 < n) : 0 < val n := div_pos (by exact_mod_cast h) scale_pos

theorem lower_ratio (x y : ℕ) (hy : 0 < y) : val (x*Q/y) ≤ val x / val y := by
  have hq := scale_pos
  have hr : (0:ℝ) < y := by exact_mod_cast hy
  have hv : (↑(x*Q/y : ℕ):ℝ) * y ≤ (x:ℝ)*Q := by exact_mod_cast Nat.div_mul_le_self (x*Q) y
  rw [val, val, val, div_div_div_cancel_right₀ hq.ne', div_le_div_iff₀ hq hr]
  exact hv

theorem Box.has.reciprocal (ha : a.has z) (hm : 0 < margin a) :
    val a.invLo ≤ 1/(2*z.im) ∧ 1/(2*z.im) ≤ val a.invHi := by
  obtain ⟨hp,hl,hh⟩ := ha.height hm
  have hu : 0 < a.hiY := hp.trans_le (by unfold Box.loY Box.hiY; omega)
  have lo := lower_ratio Q (2*a.hiY) (by positivity)
  have hi := ratio_bound Q (2*a.loY) (by positivity)
  rw [val_Q, multiple_val, Nat.cast_ofNat] at lo hi
  have hz := (val_pos hp).trans_le hl
  constructor
  · exact lo.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  exact (one_div_le_one_div_of_le (by have := val_pos hp; positivity) (by linarith)).trans hi

theorem Box.has.shift (ha : a.has z) (hm : 0 < margin a) :
    a.shift.has (Complex.I / (2*(z.im:ℂ))) := by
  obtain ⟨hl,hu⟩ := ha.reciprocal hm
  have he : a.invLo ≤ a.invHi := by
    have h := (div_le_div_iff_of_pos_right scale_pos).mp (hl.trans hu)
    exact_mod_cast h
  let m := (a.invHi + a.invLo)/2
  have hm₁ : m ≤ a.invHi := by unfold m; omega
  have hm₂ : m ≤ a.invLo + (a.invHi - m) := by unfold m; omega
  have hm₃ : val m + val (a.invHi-m) = val a.invHi := by
    rw [← add_val, Nat.add_sub_of_le hm₁]
  have hm₄ : val m ≤ val a.invLo + val (a.invHi-m) := by
    rw [← add_val]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hm₂) scale_pos.le
  have hc : a.shift.p.center = (val m:ℂ)*Complex.I := by
    change (Point.mk 0 m).center = (val m:ℂ)*Complex.I
    apply Complex.ext <;> simp [Point.center, val]
  have hx : Complex.I / (2*(z.im:ℂ)) = ((1/(2*z.im):ℝ):ℂ)*Complex.I := by
    push_cast
    ring
  rw [Box.has, hc, hx, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
  change -val (a.invHi-m) ≤ _ ∧ _ ≤ val (a.invHi-m)
  constructor <;> linarith

end Virial.Grid
