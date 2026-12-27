import Virial.ForwardFixed

/-! From a complex proposal at the center to a certified solution over
the entire parameter disk. -/
noncomputable section
namespace Virial.Forward

private theorem convert_gap {x y : ℂ} {t : ℝ}
    (hx : x.im < 0) (hy : y.im < 0) (ht : 0 ≤ t)
    (h : gap x y ≤ t^2 / (1+t)) : ‖x-y‖ ≤ t * (-y.im) := by
  have he := (div_le_div_iff₀ (mul_pos_of_neg_of_neg hx hy) (by positivity : 0 < 1+t)).mp h
  have hh : x.im * y.im ≤ (‖x-y‖ + -y.im) * (-y.im) := by
    have hi := Complex.abs_im_le_norm (x-y)
    rw [Complex.sub_im] at hi
    have hz := (neg_le_abs (x.im - y.im)).trans hi
    nlinarith [mul_le_mul_of_nonneg_right hz (neg_nonneg.mpr hy.le)]
  have hl := he.trans (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
  by_contra! hb
  have hp : 0 < ‖x-y‖ := lt_of_le_of_lt (mul_nonneg ht (neg_nonneg.mpr hy.le)) hb
  have hu := mul_pos (sub_pos.mpr hb) (show 0 < (1+t)*‖x-y‖ + t*(-y.im) from
    add_pos_of_pos_of_nonneg (mul_pos (by positivity) hp) (mul_nonneg ht (by linarith)))
  nlinarith only [hu, hl]

theorem disk_gap {c z w : ℂ} {r e : ℝ} (hr : 0 ≤ r) (he : 0 ≤ e)
    (h : 0 < c.im - r - 2*e) (hz : ‖z-c‖ ≤ r) (hw : ‖w-c‖ ≤ e) :
    let t := (r+e)/(c.im-r-2*e)
    gap z w ≤ t^2/(1+t) := by
  have ha := (Complex.abs_im_le_norm (z-c)).trans hz
  have hb := (Complex.abs_im_le_norm (w-c)).trans hw
  rw [Complex.sub_im, abs_le] at ha hb
  have hp : 0 < c.im - e := by linarith
  have hs : c.im - r - 2*e ≤ z.im := by linarith
  have ht : c.im - e ≤ w.im := by linarith
  have hn : ‖z-w‖ ≤ r+e := by
    have hd := norm_sub_le (z-c) (w-c)
    rw [sub_sub_sub_cancel_right] at hd
    exact hd.trans (add_le_add hz hw)
  calc
    gap z w ≤ (r+e)^2 / ((c.im-r-2*e)*(c.im-e)) :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn 2)
        (mul_pos (h.trans_le hs) (hp.trans_le ht)).le).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos h hp)
          (mul_le_mul hs ht hp.le (h.trans_le hs).le))
    _ = _ := by
      have hd : 1 + (r+e)/(c.im-r-2*e) = (c.im-e)/(c.im-r-2*e) := by
        rw [← div_self h.ne', ← add_div]
        congr 1
        ring
      change _ = ((r+e)/(c.im-r-2*e))^2 / (1+(r+e)/(c.im-r-2*e))
      rw [hd, div_pow, div_div_eq_mul_div, pow_two (c.im-r-2*e)]
      field_simp

theorem im_pos {c z : ℂ} {r e : ℝ} (he : 0 ≤ e) (h : 0 < c.im - r - 2*e)
    (hz : ‖z-c‖ ≤ r) : 0 < z.im := by
  have ha := (Complex.abs_im_le_norm (z-c)).trans hz
  rw [Complex.sub_im, abs_le] at ha
  linarith

variable {ι : Type*} [Fintype ι] [Nonempty ι] (L : ι → List ι)

def input (v : ι → ℂ) (i : ι) := (v i)⁻¹ + ((L i).map v).sum

theorem enclose {c z : ℂ} {r e : ℝ} {v : ι → ℂ}
    (hv : Lower v) (he : 0 ≤ e) (h : 0 < c.im - r - 2*e)
    (hd : ∀ i, ‖input L v i - c‖ ≤ e) (hz : ‖z-c‖ ≤ r) :
    ∃ x, Lower x ∧ next L (fun _ => z) x = x ∧
      ∀ i, ‖x i - v i‖ ≤ (r+e) / (c.im-r-2*e) * (-(v i).im) := by
  have hr := (norm_nonneg _).trans hz
  have hp := im_pos he h hz
  have hw (i : ι) : 0 < (input L v i).im := by
    have hh := (Complex.abs_im_le_norm _).trans (hd i)
    rw [Complex.sub_im, abs_le] at hh
    linarith
  have ev : next L (input L v) v = v := by
    funext i
    simp [next, denom, input]
  obtain ⟨x,hx,ex⟩ := exists_lower L hp
  refine ⟨x,hx,ex,fun i => convert_gap (hx i) (hv i) (by positivity) ?_⟩
  exact compare L (fun _ => hp) hw hx hv ex ev (fun j => disk_gap hr he h hz (hd j)) i

end Virial.Forward
