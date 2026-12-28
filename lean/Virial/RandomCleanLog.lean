import Virial.RandomCutoff
import Virial.RandomExcessControl
import Virial.RandomClean
import Virial.RandomSwitch

/-!
# Cleanliness through a logarithmic cutoff

A failed clean event has at least one exceptional support. Summing its
expected count over the positive orders costs at most one extra cutoff
factor. A fixed positive simplicity floor transfers the limit to the
conditioned pairing law.
-/

noncomputable section
open Finset Filter Topology
open scoped Classical

namespace Virial.RandomMatching

variable {n r m : ℕ} {c : ℝ}

private lemma clean_mark_fraction (Q : Pairing n r → Prop) :
    pairingFraction n r Q = pairAvg (fun p => mark (Q p)) := by
  unfold pairingFraction eventSet pairAvg
  rw [mark_sum univ Q]

private lemma clean_fraction_le_one (Q : Pairing n r → Prop) :
    pairingFraction n r Q ≤ 1 := by
  rw [clean_mark_fraction Q]
  exact (pairAvg_mono (f := fun p => mark (Q p)) (g := fun _ => 1)
    (fun p => mark_le_one (Q p))).trans_eq (pairAvg_const n r 1)

private lemma clean_indicator_le (p : Pairing n r) (m : ℕ) :
    1 - mark (Clean p m) ≤ ∑ e ∈ range (m+1), ((exceptionalPairs p e).card : ℝ) := by
  by_cases h : Clean p m
  · rw [mark_of_true h, sub_self]
    exact sum_nonneg fun _ _ => by positivity
  unfold Clean at h
  push Not at h
  obtain ⟨e, he, hne⟩ := h
  have hp : (1 : ℝ) ≤ (exceptionalPairs p e).card := by
    exact_mod_cast card_pos.mpr hne
  exact (sub_le_self _ (mark_nonneg _)).trans (hp.trans
    (single_le_sum (f := fun j => ((exceptionalPairs p j).card : ℝ))
      (fun _ _ => by positivity) (mem_range_succ_iff.mpr he)))

theorem clean_union_bound (n r m : ℕ) :
    1 - pairingFraction n r (fun p => Clean p m) ≤
      ∑ e ∈ range (m+1), pairAvg (fun p : Pairing n r => ((exceptionalPairs p e).card : ℝ)) := by
  have h := pairAvg_mono
    (f := fun p : Pairing n r => 1 - mark (Clean p m))
    (g := fun p => ∑ e ∈ range (m+1), ((exceptionalPairs p e).card : ℝ))
    (fun p => clean_indicator_le p m)
  rw [pairAvg_sub, pairAvg_const, pairAvg_sum (range (m+1))
    (fun e (p : Pairing n r) => ((exceptionalPairs p e).card : ℝ))] at h
  rw [clean_mark_fraction]
  exact h

private lemma clean_loss_mono (n r : ℕ) {e m : ℕ} (he : e ≤ m) :
    Excess.loss n r e ≤ Excess.loss n r m := by
  unfold Excess.loss
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr he) 3) (by positivity)) (by positivity)

/-- A bound on the unconditional failure probability, also valid at cutoff zero. -/
theorem clean_log_bound (hr : 3 ≤ r) (hn : 0 < n) (hm : m ≤ n)
    (hz : (m : ℝ)^2 / n ≤ 1/2) (hl : Excess.loss n r m ≤ 1/2) :
    1 - pairingFraction n r (fun p => Clean p m) ≤
      (48 * (r : ℝ)^2) * ((m : ℝ)^4 * ((r : ℝ)-1)^m / n) := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hq : 1 ≤ (r : ℝ)-1 := by linarith
  have hq₀ : 0 ≤ (r : ℝ)-1 := by linarith
  have hu : 0 ≤ Excess.loss n r m := by unfold Excess.loss; positivity
  refine (clean_union_bound n r m).trans ?_
  calc
    _ ≤ ∑ e ∈ range (m+1), 12 * Excess.loss n r e * ((r : ℝ)-1)^e := by
      refine sum_le_sum fun e he => ?_
      have he' := mem_range_succ_iff.mp he
      have hz' : (e : ℝ)^2 / n ≤ (m : ℝ)^2 / n :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr he') 2)
          (by positivity)
      exact (Excess.finite_excess hr hn (he'.trans hm) (hz'.trans hz)
        ((clean_loss_mono n r he').trans hl)).1
    _ ≤ ∑ _e ∈ range m, 12 * Excess.loss n r m * ((r : ℝ)-1)^m := by
      have h₀ : Excess.loss n r 0 = 0 := by simp [Excess.loss]
      rw [sum_range_succ', h₀, mul_zero, zero_mul, add_zero]
      refine sum_le_sum fun e he => ?_
      have hem : e+1 ≤ m := mem_range.mp he
      exact mul_le_mul (mul_le_mul_of_nonneg_left (clean_loss_mono n r hem) (by norm_num))
        (pow_le_pow_right₀ hq hem) (pow_nonneg hq₀ _) (by positivity)
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      unfold Excess.loss
      ring

theorem logCut_excess_conditions (r : ℕ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ logCut c n ≤ n ∧
      (logCut c n : ℝ)^2 / n ≤ 1/2 ∧ Excess.loss n r (logCut c n) ≤ 1/2 := by
  have hl : Tendsto (fun n => Excess.loss n r (logCut c n)) atTop (𝓝 0) := by
    simpa only [Excess.loss, ← mul_div_assoc, mul_zero] using
      (logCut_pow_div hc 3).const_mul (4 * (r : ℝ)^2)
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (logCut_pow_div hc 1).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    (logCut_pow_div hc 2).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)),
    hl.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with n hn hm hz hu
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  change (logCut c n : ℝ)^1 / n < 1 at hm
  change (logCut c n : ℝ)^2 / n < 1/2 at hz
  change Excess.loss n r (logCut c n) < 1/2 at hu
  rw [pow_one, div_lt_iff₀ hn', one_mul] at hm
  exact ⟨hn, Nat.cast_le.mp hm.le, hz.le, hu.le⟩

theorem clean_log_pairing (hr : 3 ≤ r) (hc : 0 < c)
    (hu : c < 1 / Real.log ((r : ℝ)-1)) :
    Tendsto (fun n => pairingFraction n r (fun p => Clean p (logCut c n))) atTop (𝓝 1) := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have ht := (logCut_geometric hc (by linarith : 1 < (r : ℝ)-1) hu 4).const_mul
    (48 * (r : ℝ)^2)
  have ht' : Tendsto (fun n => 1 - (48 * (r : ℝ)^2) *
      ((logCut c n : ℝ)^4 * ((r : ℝ)-1)^(logCut c n) / n)) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht' tendsto_const_nhds ?_ ?_
  · filter_upwards [logCut_excess_conditions r hc] with n h
    obtain ⟨hn, hm, hz, hl⟩ := h
    linarith only [clean_log_bound hr hn hm hz hl]
  · exact Eventually.of_forall fun n => clean_fraction_le_one (fun p : Pairing n r =>
      Clean p (logCut c n))

private lemma clean_conditional_bounds (Q : Pairing n r → Prop) {b : ℝ} (hb : 0 < b)
    (hs : b ≤ pairingFraction n r SimplePair) :
    1 - (1 - pairingFraction n r Q) / b ≤
      pairingFraction n r (fun p => SimplePair p ∧ Q p) / pairingFraction n r SimplePair ∧
    pairingFraction n r (fun p => SimplePair p ∧ Q p) / pairingFraction n r SimplePair ≤ 1 := by
  have hpos := hb.trans_le hs
  have hsub : pairingFraction n r (fun p => SimplePair p ∧ Q p) ≤
      pairingFraction n r SimplePair := by
    rw [clean_mark_fraction, clean_mark_fraction]
    refine pairAvg_mono fun p => ?_
    rw [mark_and]
    exact mul_le_of_le_one_right (mark_nonneg _) (mark_le_one _)
  have hbad : pairingFraction n r SimplePair -
      pairingFraction n r (fun p => SimplePair p ∧ Q p) ≤ 1 - pairingFraction n r Q := by
    rw [clean_mark_fraction, clean_mark_fraction, clean_mark_fraction,
      ← pairAvg_const n r 1, ← pairAvg_sub, ← pairAvg_sub]
    refine pairAvg_mono fun p => ?_
    by_cases h : Q p
    · simp [h]
    · simp [h, mark_le_one]
  have hfail := (div_le_div_of_nonneg_right hbad hpos.le).trans
    (div_le_div_of_nonneg_left (sub_nonneg.mpr (clean_fraction_le_one Q)) hb hs)
  rw [sub_div, div_self hpos.ne'] at hfail
  exact ⟨by linarith only [hfail], (div_le_one hpos).mpr hsub⟩

/-- An event on pairings of probability tending to one retains this property
when conditioned on simplicity. No invariance under relabelling is needed. -/
theorem pairing_tendsto_one_given_simple (hr : 0 < r) (Q : ∀ n, Pairing n r → Prop)
    (hQ : Tendsto (fun n => pairingFraction n r (Q n)) atTop (𝓝 1)) :
    Tendsto (fun n => pairingFraction n r (fun p => SimplePair p ∧ Q n p) /
      pairingFraction n r SimplePair) atTop (𝓝 1) := by
  obtain ⟨b, hb, hs⟩ := simplicity_floor hr
  have ht : Tendsto (fun n => 1 - (1 - pairingFraction n r (Q n)) / b) atTop (𝓝 1) := by
    have h₁ := (tendsto_const_nhds (x := (1 : ℝ))).sub hQ
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (h₁.div_const b)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [hs] with n hn
    exact (clean_conditional_bounds (Q n) hb hn).1
  · filter_upwards [hs] with n hn
    exact (clean_conditional_bounds (Q n) hb hn).2

theorem clean_log_simple (hr : 3 ≤ r) (hc : 0 < c)
    (hu : c < 1 / Real.log ((r : ℝ)-1)) :
    Tendsto (fun n => pairingFraction n r (fun p => SimplePair p ∧ Clean p (logCut c n)) /
      pairingFraction n r SimplePair) atTop (𝓝 1) :=
  pairing_tendsto_one_given_simple (by omega : 0 < r) (fun n p => Clean p (logCut c n))
    (clean_log_pairing hr hc hu)

/-- A graph property implied by a clean simple lift holds with probability tending to one. -/
theorem clean_log_transfer (hr : 3 ≤ r) (hc : 0 < c)
    (hu : c < 1 / Real.log ((r : ℝ)-1)) (P : ∀ n, Adj n → Prop)
    (hgood : ∀ n (p : Pairing n r), SimplePair p → Clean p (logCut c n) → P n (pairGraph p)) :
    Tendsto (fun n => fraction n r (P n)) atTop (𝓝 1) := by
  obtain ⟨b, hb, hs⟩ := simplicity_floor (by omega : 0 < r)
  exact typical_of_pairings hb hs P (fun n p => Clean p (logCut c n)) hgood
    (clean_log_pairing hr hc hu)

end Virial.RandomMatching
