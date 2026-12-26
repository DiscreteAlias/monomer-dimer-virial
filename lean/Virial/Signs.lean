import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith

/-!
# From pressure to entropy (audit, pp. 6 and 10)

All estimates ignore finitely many indices. A rate is specified by exponential
upper and lower tests, and then converted to the real limsup in the paper.
The two signs use the same comparison with an error of at most one.
-/

namespace Virial.Signs

open Filter

/-- The entropy convention imposes no relation at indices zero and one. -/
def CoefficientIdentity (m a : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → m k = 1 / (k : ℝ) - ((k : ℝ) - 1) * a k

/-- There are arbitrarily large indices with a positive term above the given power. -/
def Exceeds (c : ℕ → ℝ) (q : ℝ) : Prop :=
  ∃ᶠ k : ℕ in atTop, q ^ k < c k

theorem Exceeds.subsequence {c : ℕ → ℝ} {q : ℝ} (h : Exceeds c q) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, q ^ φ n < c (φ n) :=
  extraction_of_frequently_atTop h

/-- Exponential growth rate of the positive part, for rates above one. -/
structure HasRate (c : ℕ → ℝ) (L : ℝ) : Prop where
  one_lt : 1 < L
  lower : ∀ q : ℝ, 1 < q → q < L → Exceeds c q
  upper : ∀ q : ℝ, L < q → ∀ᶠ k : ℕ in atTop, c k ≤ q ^ k

variable {m a c d : ℕ → ℝ} {q r L : ℝ}

/-- Weakening the exponential base absorbs the linear factor in the identity. -/
theorem eventually_mul_pow_lt (hq : 0 ≤ q) (hqr : q < r) :
    ∀ᶠ k : ℕ in atTop, (k : ℝ) * q ^ k < r ^ k := by
  have hr := hq.trans_lt hqr
  have h := tendsto_self_mul_const_pow_of_lt_one
    (div_nonneg hq hr.le) ((div_lt_one hr).2 hqr)
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with k hk
  change (k : ℝ) * (q / r) ^ k < 1 at hk
  rwa [div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos hr k), one_mul] at hk

private def ComparableTail (c d : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → |c k - ((k : ℝ) - 1) * d k| ≤ 1

private theorem comparable (h : CoefficientIdentity m a) :
    ComparableTail m (-a) ∧ ComparableTail (-m) a := by
  have hb (k : ℕ) (hk : 2 ≤ k) : |1 / (k : ℝ)| ≤ 1 := by
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < k := by linarith
    rw [abs_of_nonneg (div_nonneg zero_le_one hk0.le), div_le_iff₀ hk0]
    linarith
  constructor
  · intro k hk
    rw [Pi.neg_apply, h k hk, mul_neg, sub_neg_eq_add, sub_add_cancel]
    exact hb k hk
  · intro k hk
    rw [Pi.neg_apply, h k hk, neg_sub, sub_right_comm, sub_self, zero_sub, abs_neg]
    exact hb k hk

private theorem transfer_lower (h : ComparableTail c d)
    (hq : 1 ≤ q) (hqr : q < r) (hc : Exceeds c r) : Exceeds d q := by
  have hp := eventually_mul_pow_lt (zero_le_one.trans hq) hqr
  unfold Exceeds at hc ⊢
  refine (hc.and_eventually (hp.and (eventually_ge_atTop 2))).mono ?_
  rintro k ⟨hk, hpow, hk2⟩
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hbound := (abs_le.mp (h k hk2)).2
  apply lt_of_not_ge
  intro hd
  have hmul := mul_le_mul_of_nonneg_left hd (show 0 ≤ (k : ℝ) - 1 by linarith)
  linarith [one_le_pow₀ hq (n := k)]

/-- Each sign transfers separately, with any smaller base at least one. -/
theorem transfer (h : CoefficientIdentity m a) (hq : 1 ≤ q) (hqr : q < r) :
    (Exceeds m r → Exceeds (-a) q) ∧ (Exceeds (-m) r → Exceeds a q) :=
  ⟨transfer_lower (comparable h).1 hq hqr, transfer_lower (comparable h).2 hq hqr⟩

private theorem transfer_rate (h : ComparableTail c d) (hc : HasRate c L) :
    HasRate d L := by
  refine ⟨hc.one_lt, ?_, ?_⟩
  · intro q hq hqL
    obtain ⟨r, hqr, hrL⟩ := exists_between hqL
    exact transfer_lower h hq.le hqr (hc.lower r (hq.trans hqr) hrL)
  · intro q hq
    filter_upwards [hc.upper q hq, eventually_ge_atTop 3] with k hk hk3
    have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    have hbound := (abs_le.mp (h k (le_trans (by decide : 2 ≤ 3) hk3))).1
    have hp : 1 ≤ q ^ k := one_le_pow₀ (hc.one_lt.trans hq).le
    apply le_of_not_gt
    intro hd
    have hmul := mul_le_mul_of_nonneg_right (show 2 ≤ (k : ℝ) - 1 by linarith)
      (show 0 ≤ d k by linarith)
    linarith

/-- The positive entropy part inherits the negative virial rate and conversely. -/
theorem transfer_rates (h : CoefficientIdentity m a)
    (hpos : HasRate m L) (hneg : HasRate (-m) L) :
    HasRate a L ∧ HasRate (-a) L :=
  ⟨transfer_rate (comparable h).2 hneg, transfer_rate (comparable h).1 hpos⟩

/-- This is the ordinary real limsup. The value assigned to the zeroth root is immaterial. -/
theorem HasRate.limsup_eq (h : HasRate c L) :
    limsup (fun k : ℕ => (max 0 (c k)) ^ (1 / (k : ℝ))) atTop = L := by
  have hu (q : ℝ) (hq : L < q) :
      ∀ᶠ k : ℕ in atTop, (max 0 (c k)) ^ (1 / (k : ℝ)) ≤ q := by
    filter_upwards [h.upper q hq, eventually_gt_atTop 0] with k hk hk0
    have hq0 : 0 ≤ q := (zero_le_one.trans h.one_lt.le).trans hq.le
    rw [one_div, Real.rpow_inv_le_iff_of_pos (le_max_left _ _) hq0 (Nat.cast_pos.mpr hk0),
      Real.rpow_natCast]
    exact max_le (pow_nonneg hq0 k) hk
  rw [Filter.limsup_eq]
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt
    ⟨L + 1, hu _ (by linarith)⟩ ?_ ?_
  · intro b hb
    change ∀ᶠ k : ℕ in atTop, (max 0 (c k)) ^ (1 / (k : ℝ)) ≤ b at hb
    apply le_of_not_gt
    intro hbl
    obtain ⟨q, hq, hqL⟩ := exists_between (max_lt h.one_lt hbl)
    obtain ⟨h1q, hbq⟩ := max_lt_iff.mp hq
    have hf : ∃ᶠ k : ℕ in atTop, q ^ k < c k := h.lower q h1q hqL
    obtain ⟨k, hk, hkb, hk0⟩ := (hf.and_eventually (hb.and (eventually_gt_atTop 0))).exists
    have hlt : q < (max 0 (c k)) ^ (1 / (k : ℝ)) := by
      rw [one_div, Real.lt_rpow_inv_iff_of_pos (zero_le_one.trans h1q.le)
        (le_max_left _ _) (Nat.cast_pos.mpr hk0), Real.rpow_natCast]
      exact hk.trans_le (le_max_right _ _)
    exact (not_lt_of_ge hkb) (hbq.trans hlt)
  · intro w hw
    obtain ⟨b, hb, hbw⟩ := exists_between hw
    exact ⟨b, hu b hb, hbw⟩

end Virial.Signs
