import Mathlib

/-!
The real exponential estimate for all orders j through n.

We rewrite the entropy expression as x times its proposed derivative plus
a function of v alone. That function vanishes at zero and has nonpositive
derivative. This proves the bound without differentiating at x = 0.
-/

noncomputable section
open scoped Topology

namespace Virial.RandomMatching

def binEntropy (t : ℝ) : ℝ :=
  -t * Real.log t - (1 - t) * Real.log (1 - t)

def saddle (q x : ℝ) : ℝ := Real.sqrt (x / (q * (q + 1 - x)))

def Phi (q x : ℝ) : ℝ :=
  ((q + 1) * binEntropy (x / (q + 1))) / 2 - q * binEntropy (x / q) -
    x * Real.log ((q + 1) * saddle q x) -
    (q - x) * Real.log (1 - saddle q x) - (1 - x) * Real.log (1 + q * saddle q x)

private def density (q v : ℝ) : ℝ := (q + 1) * q * v^2 / (1 + q * v^2)

private def slopeLog (q v : ℝ) : ℝ :=
  Real.log (1 + q * v) - Real.log (1 + v) - Real.log q / 2

private def slopeD (q v : ℝ) : ℝ := q / (1 + q * v) - 1 / (1 + v)

private def correction (q v : ℝ) : ℝ :=
  q * Real.log (1 + v) - Real.log (1 + q * v) -
    ((q - 1) / 2) * Real.log (1 + q * v^2)

private lemma saddle_data {q x : ℝ} (hq : 2 ≤ q) (hx : 0 < x) (hxq : x < q) :
    0 < saddle q x ∧ saddle q x < 1 ∧
    q * (q + 1 - x) * (saddle q x)^2 = x ∧ x = density q (saddle q x) := by
  have hq₀ : 0 < q := by linarith
  have hr : 0 < q + 1 - x := by linarith
  have hd := mul_pos hq₀ hr
  have hp : 0 < saddle q x := Real.sqrt_pos.mpr (div_pos hx hd)
  have he : q * (q + 1 - x) * (saddle q x)^2 = x := by
    unfold saddle
    rw [Real.sq_sqrt (div_pos hx hd).le, mul_div_cancel₀ _ hd.ne']
  have hs : (saddle q x)^2 < 1 := by
    apply (mul_lt_mul_iff_right₀ hd).mp
    rw [he, mul_one]
    nlinarith [mul_pos (show 0 < q + 1 by linarith) (sub_pos.mpr hxq)]
  refine ⟨hp, by nlinarith, he, ?_⟩
  unfold density
  rw [eq_div_iff (by positivity : 1 + q * (saddle q x)^2 ≠ 0)]
  linear_combination -he

private lemma entropy_mul {a x : ℝ} (hx : 0 < x) (h : x < a) :
    a * binEntropy (x / a) =
    a * Real.log a - x * Real.log x - (a - x) * Real.log (a - x) := by
  have ha := hx.trans h
  have hd : 1 - x / a = (a - x) / a := by rw [sub_div, div_self ha.ne']
  unfold binEntropy
  rw [hd, Real.log_div hx.ne' ha.ne', Real.log_div (sub_pos.mpr h).ne' ha.ne']
  field_simp
  ring

private lemma phi_split {q x : ℝ} (hq : 2 ≤ q) (hx : 0 < x) (hxq : x < q) :
    Phi q x = x * slopeLog q (saddle q x) + correction q (saddle q x) := by
  obtain ⟨hp, hlt, he, _⟩ := saddle_data hq hx hxq
  unfold Phi slopeLog correction
  set v := saddle q x
  have hq₀ : 0 < q := by linarith
  have hr : 0 < q + 1 := by linarith
  have ha : 0 < q + 1 - x := by linarith
  have hb := sub_pos.mpr hxq
  have hm := sub_pos.mpr hlt
  have hu : 0 < 1 + q * v^2 := by positivity
  have LX : Real.log x = Real.log q + Real.log (q + 1 - x) + 2 * Real.log v := by
    calc
      Real.log x = Real.log (q * (q + 1 - x) * v^2) := congrArg Real.log he.symm
      _ = _ := by
        rw [Real.log_mul (mul_pos hq₀ ha).ne' (by positivity : v^2 ≠ 0),
          Real.log_mul hq₀.ne' ha.ne', Real.log_pow]
        norm_num
  have LR : Real.log (q + 1) = Real.log (q + 1 - x) + Real.log (1 + q * v^2) := by
    rw [← Real.log_mul ha.ne' hu.ne']
    congr 1
    linear_combination -he
  have LQ : Real.log (q - x) =
      Real.log q + Real.log (q + 1 - x) + Real.log (1 - v) + Real.log (1 + v) -
        Real.log (q + 1) := by
    have hprod : (q - x) * (q + 1) = q * (q + 1 - x) * (1 - v) * (1 + v) := by
      linear_combination he
    rw [eq_sub_iff_add_eq, ← Real.log_mul hb.ne' hr.ne', hprod,
      Real.log_mul (by positivity : q * (q + 1 - x) * (1 - v) ≠ 0) (by positivity : 1 + v ≠ 0),
      Real.log_mul (mul_pos hq₀ ha).ne' hm.ne', Real.log_mul hq₀.ne' ha.ne']
  rw [entropy_mul hx (by linarith : x < q + 1), entropy_mul hx hxq,
    Real.log_mul hr.ne' hp.ne', LX, LQ, LR]
  ring

private lemma slopeLog_eq {q v : ℝ} (hq : 0 < q) (hv : 0 ≤ v) :
    slopeLog q v = Real.log ((1 + q * v) / (Real.sqrt q * (1 + v))) := by
  unfold slopeLog
  rw [Real.log_div (by positivity : 1 + q * v ≠ 0)
    (by positivity : Real.sqrt q * (1 + v) ≠ 0),
    Real.log_mul (Real.sqrt_pos.mpr hq).ne' (by positivity : 1 + v ≠ 0), Real.log_sqrt hq.le]
  ring

private lemma logLinear_deriv {q v : ℝ} (hq : 0 < q) (hv : 0 ≤ v) :
    HasDerivAt (fun t => Real.log (1 + q * t)) (q / (1 + q * v)) v := by
  simpa only [mul_one] using
    (((hasDerivAt_id' v).const_mul q).const_add (1 : ℝ)).log
      (by positivity : 1 + q * v ≠ 0)

private lemma slopeLog_deriv {q v : ℝ} (hq : 0 < q) (hv : 0 ≤ v) :
    HasDerivAt (slopeLog q) (slopeD q v) v := by
  have d₁ := logLinear_deriv hq hv
  have d₂ := logLinear_deriv (q := 1) zero_lt_one hv
  simp only [one_mul] at d₂
  exact (d₁.sub d₂).sub_const (Real.log q / 2)

private lemma correction_deriv {q v : ℝ} (hq : 0 < q) (hv : 0 ≤ v) :
    HasDerivAt (correction q) (-density q v * slopeD q v) v := by
  have d₁ := logLinear_deriv hq hv
  have d₂ := logLinear_deriv (q := 1) zero_lt_one hv
  simp only [one_mul] at d₂
  have d₃ : HasDerivAt (fun t : ℝ => Real.log (1 + q * t^2))
      (q * (2 * v) / (1 + q * v^2)) v := by
    simpa using ((((hasDerivAt_id' v).fun_pow 2).const_mul q).const_add (1 : ℝ)).log
      (by positivity : 1 + q * v^2 ≠ 0)
  have he : q * (1 / (1 + v)) - q / (1 + q * v) -
      (q - 1) / 2 * (q * (2 * v) / (1 + q * v^2)) = -density q v * slopeD q v := by
    unfold density slopeD
    field_simp
    ring
  rw [← he]
  exact ((d₂.const_mul q).sub d₁).sub (d₃.const_mul ((q - 1) / 2))

private lemma correction_nonpos {q v : ℝ} (hq : 2 ≤ q) (hv : 0 < v) :
    correction q v ≤ 0 := by
  have hq₀ : 0 < q := by linarith
  have hc : ContinuousOn (correction q) (Set.Icc 0 v) := by
    intro x hx
    exact (correction_deriv hq₀ hx.1).continuousAt.continuousWithinAt
  obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope (correction q)
    (fun t => -density q t * slopeD q t) hv hc (fun _ ht => correction_deriv hq₀ ht.1.le)
  have hy₀ : 0 < y := hy.1
  have hd : 0 ≤ density q y := by unfold density; positivity
  have hs : 0 ≤ slopeD q y := by
    unfold slopeD
    rw [sub_nonneg, div_le_div_iff₀ (by positivity : 0 < 1 + y)
      (by positivity : 0 < 1 + q * y)]
    nlinarith
  have hnon := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) hs
  rw [he, show correction q 0 = 0 by simp [correction], sub_zero, sub_zero] at hnon
  simpa using (div_le_iff₀ hv).mp hnon

/-- The stated derivative on the open interval, including x = 1 when q ≥ 2. -/
theorem phi_hasDerivAt {q x : ℝ} (hq : 2 ≤ q) (hx : 0 < x) (hxq : x < q) :
    HasDerivAt (Phi q)
      (Real.log ((1 + q * saddle q x) / (Real.sqrt q * (1 + saddle q x)))) x := by
  obtain ⟨hp, _, _, he⟩ := saddle_data hq hx hxq
  have hq₀ : 0 < q := by linarith
  have hd : 0 < q * (q + 1 - x) := mul_pos hq₀ (by linarith)
  have db : DifferentiableAt ℝ (fun t : ℝ => t / (q * (q + 1 - t))) x := by
    fun_prop (disch := exact hd.ne')
  have dv : DifferentiableAt ℝ (saddle q) x := db.sqrt (div_pos hx hd).ne'
  have d₁ := (slopeLog_deriv hq₀ hp.le).comp x dv.hasDerivAt
  have d₂ := (correction_deriv hq₀ hp.le).comp x dv.hasDerivAt
  have d₃ : HasDerivAt
      (fun t => t * slopeLog q (saddle q t) + correction q (saddle q t))
      (1 * slopeLog q (saddle q x) + x * (slopeD q (saddle q x) * deriv (saddle q) x) +
        (-density q (saddle q x) * slopeD q (saddle q x)) * deriv (saddle q) x) x :=
    ((hasDerivAt_id' x).mul d₁).add d₂
  rw [← he] at d₃
  rw [← slopeLog_eq hq₀ hp.le]
  have d : HasDerivAt
      (fun t => t * slopeLog q (saddle q t) + correction q (saddle q t))
      (slopeLog q (saddle q x)) x := by
    convert d₃ using 1
    ring
  apply d.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx hxq] with t ht
  exact phi_split hq ht.1 ht.2

theorem saddle_ratio_le {q x : ℝ} (hq : 2 ≤ q) (hx : 0 < x) (hx₁ : x ≤ 1) :
    (1 + q * saddle q x) / (Real.sqrt q * (1 + saddle q x)) ≤
      2 * Real.sqrt q / (q + 1) := by
  obtain ⟨hp, _, he, _⟩ := saddle_data hq hx (by linarith)
  set v := saddle q x
  have hq₀ : 0 < q := by linarith
  have hs : (q * v)^2 ≤ 1 := calc
    _ = q * q * v^2 := by ring
    _ ≤ q * (q + 1 - x) * v^2 := by gcongr; linarith
    _ = x := he
    _ ≤ 1 := hx₁
  have hv : q * v ≤ 1 := by nlinarith
  have hroot : 2 * Real.sqrt q * (Real.sqrt q * (1 + v)) = 2 * q * (1 + v) := by
    calc
      _ = 2 * (Real.sqrt q)^2 * (1 + v) := by ring
      _ = _ := by rw [Real.sq_sqrt hq₀.le]
  rw [div_le_div_iff₀ (by positivity : 0 < Real.sqrt q * (1 + v))
    (by positivity : 0 < q + 1), hroot]
  nlinarith [mul_nonneg (show 0 ≤ q - 1 by linarith) (sub_nonneg.mpr hv)]

/-- Use a pointwise bound on the saddle ratio to retain decay on shorter intervals. -/
theorem phi_le_of_ratio {q x b : ℝ} (hq : 2 ≤ q) (hx : 0 ≤ x) (hx₁ : x ≤ 1)
    (hb : (1 + q * saddle q x) / (Real.sqrt q * (1 + saddle q x)) ≤ b) :
    Phi q x ≤ x * Real.log b := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [Phi, saddle, binEntropy]
  have hq₀ : 0 < q := by linarith
  have hxq : x < q := by linarith
  have hp := (saddle_data hq h hxq).1
  rw [phi_split hq h hxq, slopeLog_eq hq₀ hp.le]
  exact (add_le_of_nonpos_right (correction_nonpos hq hp)).trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hb) h.le)

/-- Entropy bound across the full closed interval. -/
theorem phi_le {q x : ℝ} (hq : 2 ≤ q) (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    Phi q x ≤ x * Real.log (2 * Real.sqrt q / (q + 1)) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [Phi, saddle, binEntropy]
  exact phi_le_of_ratio hq h.le hx₁ (saddle_ratio_le hq h hx₁)

/-- The exponential factor for a level j is bounded by a geometric sequence. -/
theorem exp_phi_le {q : ℝ} (hq : 2 ≤ q) {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    Real.exp ((n : ℝ) * Phi q ((j : ℝ) / n)) ≤ (2 * Real.sqrt q / (q + 1))^j := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hq₀ : 0 < q := by linarith
  have hj₀ : (j : ℝ) / n ≤ 1 := (div_le_one hn₀).mpr (by exact_mod_cast hj)
  have h := mul_le_mul_of_nonneg_left (phi_le hq (by positivity) hj₀) hn₀.le
  rw [← mul_assoc, mul_div_cancel₀ _ hn₀.ne'] at h
  apply (Real.exp_le_exp.mpr h).trans
  rw [Real.exp_nat_mul, Real.exp_log (by positivity : 0 < 2 * Real.sqrt q / (q + 1))]

theorem geometric_rate_lt_one {q : ℝ} (hq : 2 ≤ q) :
    2 * Real.sqrt q / (q + 1) < 1 := by
  have hq₀ : 0 < q := by linarith
  have hr := Real.sq_sqrt hq₀.le
  have hs : 1 < Real.sqrt q := by
    by_contra! h
    nlinarith [Real.sqrt_nonneg q]
  rw [div_lt_one (by positivity : 0 < q + 1)]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hs)]

/-- The fixed weight S = 1.02 leaves a summable geometric factor for every q ≥ 2. -/
theorem weighted_rate_lt_one {q : ℝ} (hq : 2 ≤ q) :
    (2 * Real.sqrt q / (q + 1)) * ((51 / 50) * (q - 1) / (q - 51 / 50)) < 1 := by
  have hq₀ : 0 < q := by linarith
  have hr : 2 * Real.sqrt q / (q + 1) ≤ 19 / 20 := by
    rw [div_le_iff₀ (by positivity : 0 < q + 1)]
    by_contra! h
    have hs := pow_le_pow_left₀ (by positivity) h.le 2
    nlinarith [Real.sq_sqrt hq₀.le, sq_nonneg (q - 2)]
  have hd : 0 < q - 51 / 50 := by linarith
  have hs : 51 / 50 * (q - 1) / (q - 51 / 50) ≤ 51 / 49 := by
    rw [div_le_iff₀ hd]
    linarith
  have hh : 0 ≤ 51 / 50 * (q - 1) / (q - 51 / 50) :=
    div_nonneg (mul_nonneg (by norm_num) (by linarith)) hd.le
  exact (mul_le_mul hr hs hh (by norm_num)).trans_lt (by norm_num)

end Virial.RandomMatching
