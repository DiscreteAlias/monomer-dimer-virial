import Virial.RandomBassTrace
/-! Push each adjacency eigenvalue through the Ihara quadratic, keeping
the two copies at a repeated root. -/
noncomputable section
open ComplexConjugate
open scoped Classical
namespace Virial.RandomMatching.Inverse.Bass

structure Pair (q u : ℝ) where
  x : ℂ
  y : ℂ
  add : x + y = (u:ℂ)
  mul : x * y = (q:ℂ)

def pair (q u : ℝ) : Pair q u := by
  let h := IsAlgClosed.exists_pow_nat_eq ((u:ℂ)^2-4*q) (show 0 < 2 by decide)
  let w := h.choose
  have hw : w^2 = (u:ℂ)^2-4*q := h.choose_spec
  exact ⟨(u+w)/2,(u-w)/2,by ring,by linear_combination -hw/4⟩

namespace Pair

variable {q u : ℝ} (p : Pair q u)

def swap : Pair q u := ⟨p.y,p.x,(add_comm _ _).trans p.add,(mul_comm _ _).trans p.mul⟩

theorem equation : p.x^2 + q = (u:ℂ) * p.x := by rw [← p.add, ← p.mul]; ring

theorem squared : (p.x^2 + q)^2 = ((u^2:ℝ):ℂ) * (p.x^2) := by
  rw [p.equation, mul_pow, Complex.ofReal_pow]

theorem powers (n : ℕ) : (powerSum q u n : ℂ) = p.x^n + p.y^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [powerSum]
  | one => simpa [powerSum] using p.add.symm
  | more n ih ih' =>
    rw [powerSum, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul,
      ih,ih',← p.add,← p.mul]
    ring

theorem even (m : ℕ) : (powerSum q u (2*m) : ℂ) = (p.x^2)^m + (p.y^2)^m := by
  rw [p.powers, pow_mul, pow_mul]

theorem split {z : ℂ} (hz : (z+q)^2 = ((u^2:ℝ):ℂ)*z) :
    z = p.x^2 ∨ z = p.y^2 := by
  rw [Complex.ofReal_pow, ← p.add, ← p.mul] at hz
  rw [← sub_eq_zero, ← sub_eq_zero (a := z) (b := p.y^2), ← mul_eq_zero]
  linear_combination hz

theorem smaller (hq : 1 < q) (hu : |u| < q+1) : ‖p.x‖ < q := by
  have hq' : 0 < q := by linarith
  by_contra! hl
  have hconj : conj p.x = p.x ∨ conj p.x = p.y := by
    have hc := congrArg (fun z : ℂ => conj z) p.equation
    simp only [map_add,map_pow,map_mul,Complex.conj_ofReal] at hc
    rw [← p.add,← p.mul] at hc
    rw [← sub_eq_zero, ← sub_eq_zero (a := conj p.x) (b := p.y), ← mul_eq_zero]
    linear_combination hc
  rcases hconj with hh|hh
  · obtain ⟨t,ht⟩ := Complex.conj_eq_iff_real.mp hh
    have he := p.equation
    rw [ht] at he
    have hr : t^2 + q = u*t := by exact_mod_cast he
    rw [ht, Complex.norm_real, Real.norm_eq_abs] at hl
    have ha : |u| * |t| = |t|^2 + q := by
      rw [← abs_mul, ← hr, sq_abs, abs_of_pos (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (hq.le.trans hl)),
      mul_lt_mul_of_pos_right hu (hq'.trans_le hl)]
  · have he := congrArg norm p.mul
    rw [← hh,norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hq'] at he
    nlinarith

theorem hits (hq : 1 < q) {t : ℝ} {z : ℂ} (hl : q ≤ ‖z‖)
    (he : (z+q)^2 = (t:ℂ)*z) :
    (if z = p.x^2 then 1 else 0 : ℕ) + (if z = p.y^2 then 1 else 0) =
    if u^2 = t then (if z^2 = (q:ℂ)^2 then 2 else 1) else 0 := by
  have hn : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have h0 (x : ℂ) (h : (x+q)^2 = ((u^2:ℝ):ℂ)*x) (hx : z = x) : u^2 = t := by
    rw [← hx,he] at h
    exact Complex.ofReal_injective (mul_right_cancel₀ hn h.symm)
  have hm : p.x^2 * p.y^2 = (q:ℂ)^2 := by rw [← mul_pow,p.mul]
  by_cases hu : u^2 = t
  · rw [if_pos hu]
    rw [← hu] at he
    rcases p.split he with hx|hy
    · have heq : z^2 = (q:ℂ)^2 ↔ z = p.y^2 := by
        rw [← hm, ← hx, sq z, mul_right_inj' hn]
      by_cases hh : z = p.y^2
      · rw [if_pos hx,if_pos hh,if_pos (heq.mpr hh)]
      · rw [if_pos hx,if_neg hh,if_neg (mt heq.mp hh)]
    · have heq : z^2 = (q:ℂ)^2 ↔ z = p.x^2 := by
        rw [← hm, ← hy, sq z, mul_left_inj' hn]
      by_cases hh : z = p.x^2
      · rw [if_pos hh,if_pos hy,if_pos (heq.mpr hh)]
      · rw [if_neg hh,if_pos hy,if_neg (mt heq.mp hh)]
  · have hn' : z ≠ p.y^2 := mt (h0 _ p.swap.squared) hu
    rw [if_neg hu,if_neg (mt (h0 _ p.squared) hu),if_neg hn',zero_add]

end Pair

theorem top_even {q u : ℝ} (ht : |u| = q+1) (m : ℕ) :
    (powerSum q u (2*m) : ℂ) = ((q:ℂ)^2)^m + 1 := by
  rcases le_total 0 u with h|h
  · rw [abs_of_nonneg h] at ht
    let p : Pair q u := ⟨q,1,by rw [ht]; push_cast; ring,by simp⟩
    simpa [p] using p.even m
  · rw [abs_of_nonpos h] at ht
    have hh : u = -(q+1) := by linarith
    let p : Pair q u := ⟨-q,-1,by rw [hh]; push_cast; ring,by ring⟩
    simpa [p] using p.even m

end Virial.RandomMatching.Inverse.Bass
