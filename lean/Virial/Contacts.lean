import Virial.Network
import Virial.PeriodGap

/-!
# Nearest neighbors at zero shear

The integer coset test reduces infinitely many block differences to
a single generator case. A projection deals with two wrong labels.
All bounds are stated for physical, unit-bond lengths.
-/

noncomputable section
open scoped InnerProductSpace

namespace Virial.Crystal

open Virial.BlockGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} {q : Color n → E}

private theorem two_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem two_bounds : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  constructor <;> nlinarith only [two_sq, Real.sqrt_nonneg 2]

theorem Gram.unit (hq : Gram q) (i : Color n) : ‖q i‖ = 1 := by
  have h := hq i i
  rw [if_pos rfl, real_inner_self_eq_norm_sq] at h
  nlinarith only [h, norm_nonneg (q i)]

theorem Gram.off (hq : Gram q) (hn : 1 < n) {i j : Color n} (h : i ≠ j) :
    ⟪q i, q j⟫_ℝ ≤ 0 := by
  rw [hq i j, if_neg h]
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  split
  · exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)
  · exact le_rfl

theorem Gram.distinct (hq : Gram q) (hn : 1 < n) : Function.Injective q := by
  intro i j h
  by_contra e
  have p := hq.off hn e
  rw [h, real_inner_self_eq_norm_sq, hq.unit] at p
  norm_num at p

variable [NeZero n]

theorem inside_sq (hq : Gram q) (x : period q) (b : Bool) (i j : Color n) :
    dist (place q (x, b, i)) (place q (x, b, j)) ^ 2 = 1 - ⟪q i, q j⟫_ℝ := by
  rw [dist_eq_norm]
  cases b <;>
    simp only [place, raw, Bool.false_eq_true, if_false, if_true, add_sub_add_left_eq_sub,
      show ∀ a b : E, -a - -b = -(a - b) from fun a b => by abel, norm_neg, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ Real.sqrt 2 / 2 by positivity), mul_pow,
      norm_sub_sq_real, hq.unit, div_pow, two_sq] <;> ring

private theorem offset_norm (hq : Gram q) (u : Site q) :
    ‖place q u - (1 + Real.sqrt 2) • raw q u‖ = Real.sqrt 2 / 2 := by
  unfold place
  rw [add_sub_cancel_left]
  split <;> simp [norm_smul, Real.norm_eq_abs, hq.unit]

theorem far (hq : Gram q) {u v : Site q}
    (h : 2 ≤ ‖raw q v - raw q u‖ ^ 2) :
    2 + Real.sqrt 2 ≤ dist (place q u) (place q v) ^ 2 := by
  have hr : Real.sqrt 2 ≤ ‖raw q v - raw q u‖ := Real.sqrt_le_iff.mpr ⟨norm_nonneg _, h⟩
  let c := fun a : Site q => (1 + Real.sqrt 2) • raw q a
  have h₁ := dist_triangle (c v) (place q v) (c u)
  have h₂ := dist_triangle (place q v) (place q u) (c u)
  rw [dist_comm (c v) (place q v), dist_eq_norm (place q v) _, offset_norm hq,
    dist_eq_norm (c v) _, show c v - c u = (1 + Real.sqrt 2) • (raw q v - raw q u)
      from (smul_sub _ _ _).symm, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ 1 + Real.sqrt 2 by positivity)] at h₁
  rw [dist_eq_norm (place q u) _, offset_norm hq, dist_comm (place q v) (place q u)] at h₂
  have h₃ : 2 ≤ dist (place q u) (place q v) := by
    linarith only [h₁, h₂, two_sq, mul_le_mul_of_nonneg_left hr
      (show 0 ≤ 1 + Real.sqrt 2 by positivity)]
  nlinarith only [two_bounds.2, h₃]

def bridge (q : Color n → E) (k i j : Color n) : E :=
  (1 + Real.sqrt 2) • q k - (Real.sqrt 2 / 2) • q i - (Real.sqrt 2 / 2) • q j

omit [NeZero n] in
theorem single_error (hq : Gram q) (k j : Color n) :
    ‖bridge q k k j‖ ^ 2 =
      2 + Real.sqrt 2 - (1 + Real.sqrt 2) * ⟪q k, q j⟫_ℝ := by
  have e : bridge q k k j =
      (1 + Real.sqrt 2 / 2) • q k - (Real.sqrt 2 / 2) • q j := by
    unfold bridge
    module
  rw [e, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul,
    norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), hq.unit, hq.unit]
  linarith only [two_sq, congrArg (fun a : ℝ => a * ⟪q k, q j⟫_ℝ) two_sq]

omit [NeZero n] in
theorem wrong (hn : 1 < n) (hq : Gram q) {k i j : Color n}
    (h : ¬(i = k ∧ j = k)) :
    2 + Real.sqrt 2 ≤ ‖bridge q k i j‖ ^ 2 := by
  have one (a : Color n) (ha : a ≠ k) : 2 + Real.sqrt 2 ≤ ‖bridge q k k a‖ ^ 2 := by
    rw [single_error hq]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 + Real.sqrt 2 by positivity)
      (hq.off hn ha.symm)]
  by_cases hi : i = k
  · subst i
    exact one j fun e => h ⟨rfl, e⟩
  by_cases hj : j = k
  · subst j
    rw [show bridge q k i k = bridge q k k i from sub_right_comm _ _ _]
    exact one i hi
  have ub := real_inner_le_norm (q k) (bridge q k i j)
  rw [hq.unit, one_mul] at ub
  have lb : 1 + Real.sqrt 2 ≤ ⟪q k, bridge q k i j⟫_ℝ := by
    unfold bridge
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hq.unit]
    have hpos : 0 ≤ Real.sqrt 2 / 2 := by positivity
    linarith only [mul_nonpos_of_nonneg_of_nonpos hpos (hq.off hn (Ne.symm hi)),
      mul_nonpos_of_nonneg_of_nonpos hpos (hq.off hn (Ne.symm hj))]
  nlinarith only [lb.trans ub, two_bounds.1, two_sq]

theorem bridge_eq (x y : period q) (i j k : Color n)
    (h : raw q (y, true, j) - raw q (x, false, i) = q k) :
    place q (y, true, j) - place q (x, false, i) = bridge q k i j := by
  simp only [place, if_true, Bool.false_eq_true, if_false, bridge]
  rw [← h]
  module

theorem mate_dist (hq : Gram q) (x : period q) (i : Color n) :
    dist (place q (x, false, i)) (place q (x + delta q i, true, i)) = 1 := by
  have h : raw q (x + delta q i, true, i) - raw q (x, false, i) = q i := by
    change (x : E) + (q i - q (base n)) + q (base n) - (x + (0 : E)) = q i
    abel
  rw [dist_comm, dist_eq_norm, bridge_eq _ _ _ _ _ h]
  have e : bridge q i i i = q i := by unfold bridge; module
  rw [e, hq.unit]

theorem bond_unit (hq : Gram q) {u v : Site q} (h : (graph q).Adj u v) :
    dist (place q u) (place q v) = 1 := by
  rcases u with ⟨x, b, i⟩
  rcases v with ⟨y, c, j⟩
  change (x = y ∧ b = c ∧ i.1 ≠ j.1) ∨ (y, c, j) = (wiring q).mate (x, b, i) at h
  rcases h with ⟨rfl, rfl, hij⟩ | h
  · have hi : i ≠ j := fun e => hij (congrArg Prod.fst e)
    have e := inside_sq hq x b i j
    rw [hq i j, if_neg hi, if_neg hij] at e
    nlinarith only [e, dist_nonneg (x := place q (x,b,i)) (y := place q (x,b,j))]
  · simp only [Wiring.mate, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    cases b
    · exact mate_dist hq x j
    · rw [dist_comm]
      have p := mate_dist hq (x - delta q j) j
      rw [sub_add_cancel] at p
      exact p

end Virial.Crystal
