import Virial.RandomMaximum
import Virial.RandomPositivity

/-! The scaled virial maximum is tight. Its weighted tails vanish uniformly in
probability, with the entire perfect-matching boundary included. -/

noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching

variable {n r k : ℕ} {T R : ℝ}

theorem graph_order_bound (hr : 2 ≤ r) (hk : 2 ≤ k) (hkn : k ≤ n) (h : ℕ → ℝ) :
    orderError n h (dRef n r) k ≤ 2 * k * |coeff n h k| := by
  have hp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hd : 1 / (2 * (k : ℝ)) ≤ coeff n (dRef n r) k :=
    (le_add_of_nonneg_right (by positivity)).trans (scaled_margins hr hk hkn).2
  rw [orderError]
  refine (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hd).trans_eq ?_
  field_simp

theorem virial_order_bound (hr : 2 ≤ r) (hk : 2 ≤ k) (hkn : k ≤ n) (h : ℕ → ℝ) :
    (n:ℝ) * orderError n h (uRef n r) k ≤
      (k:ℝ)^2 * (k-1) * |coeff n h k| := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (k:ℝ) ≤ n := by exact_mod_cast hkn
  have hp : 0 < (k:ℝ) * (k-1) := mul_pos (by linarith) (by linarith)
  have hu := (div_le_iff₀ hp).mp (scaled_margins hr hk hkn).1
  have hx : (n:ℝ) ≤ (k:ℝ) * (n-k+1) := by
    nlinarith only [mul_nonneg (show (0:ℝ) ≤ k-1 by linarith) (sub_nonneg.mpr hn')]
  have hs : (n:ℝ) ≤ (k:ℝ)^2 * (k-1) * coeff n (uRef n r) k := by
    refine (hx.trans (mul_le_mul_of_nonneg_left hu (by positivity))).trans_eq ?_
    ring
  rw [orderError, ← mul_div_assoc, div_le_iff₀ (coeff_margin_pos hr hk hkn (Or.inr rfl))]
  exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans_eq (by ring)

def scaledVirial (n r : ℕ) (h : ℕ → ℝ) (k : ℕ) : ℝ :=
  n * orderError n h (uRef n r) k

theorem scaledVirial_bound (hr : 2 ≤ r) (hk : 2 ≤ k) (hkn : k ≤ n) (h : ℕ → ℝ) :
    scaledVirial n r h k ≤ (k:ℝ)^3 * |coeff n h k| := by
  refine (virial_order_bound hr hk hkn h).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)

theorem weighted_virial_tail {b : ℕ} {C : ℝ} (hr : 2 ≤ r) (hb : 2 ≤ b)
    (hT : 1 ≤ T) (hR : T < R) (hc : 0 ≤ C)
    (hh : ∀ j : ℕ, b ≤ j → (j:ℝ)^3 / (R/T)^j ≤ C) (h : ℕ → ℝ) :
    ∑ j ∈ Icc b n, T^j * scaledVirial n r h j ≤ C * wt n R h := by
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hp := ht.trans hR
  rw [wt, mul_sum]
  calc
    _ ≤ ∑ j ∈ Icc b n, C * (R^j * |coeff n h j|) := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨hl,hu⟩ := mem_Icc.mp hj
      have hd := hh j hl
      rw [div_pow, div_div_eq_mul_div, div_le_iff₀ (by positivity)] at hd
      calc
        _ ≤ T^j * ((j:ℝ)^3 * |coeff n h j|) :=
          mul_le_mul_of_nonneg_left (scaledVirial_bound hr (hb.trans hl) hu h) (by positivity)
        _ = (↑j^3 * T^j) * |coeff n h j| := by ring
        _ ≤ _ := by rw [← mul_assoc C]; exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun _ hj => mem_range_succ_iff.mpr (mem_Icc.mp hj).2) (fun _ _ _ => by positivity)

theorem residual_tight (hr : 3 ≤ r) (hR : 1 ≤ R) (h : R < 51/50) : Tight r R :=
  tight_of_blocks (by omega) hR h (counts_of_levels hr (levelMoments hr))
    (fixedBlocks_of_moments (by norm_num) (logMoments hr))

/-- At each smaller weight, one deterministic cutoff works for all sufficiently
large sizes outside a set of arbitrarily small probability. -/
theorem virial_tail_tight (hr : 3 ≤ r) (hT : 1 ≤ T) (hS : T < 51/50)
    {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ᶠ n : ℕ in atTop, 1 - δ < fraction n r (fun A =>
      ∑ j ∈ Icc b n, T^j * scaledVirial n r (residual n r (matchingCount A)) j < ε) := by
  obtain ⟨S,hTS,hSS⟩ := exists_between hS
  obtain ⟨M,hM,hg⟩ := residual_tight hr (hT.trans hTS.le) hSS δ hd
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 3 ((one_lt_div ht).mpr hTS)
  have hpos : 0 < ε/(M+1) := by positivity
  obtain ⟨b,hb⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hpos))
  refine ⟨max 2 b, le_max_left _ _, ?_⟩
  filter_upwards [hg] with n hn
  refine hn.trans_le (fraction_mono ?_)
  intro A _ hw
  refine (weighted_virial_tail (by omega : 2 ≤ r) (le_max_left 2 b) hT hTS hpos.le
    (fun j hj => (hb j ((le_max_right 2 b).trans hj)).le) _).trans_lt ?_
  refine (mul_lt_mul_of_pos_left (hw.trans_lt (lt_add_one M)) hpos).trans_eq ?_
  exact div_mul_cancel₀ _ (by positivity)

/-- In the simple labelled law, n times the full virial error is bounded in probability. -/
theorem virial_max_tight (hr : 3 ≤ r) {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, 1 - δ < fraction n r (fun A =>
      (n:ℝ) * maxError n (virialSeq (matchingCount A)) (uRef n r) ≤ C) := by
  let S : ℝ := 101/100
  have hS : 1 < S := by norm_num [S]
  obtain ⟨M,hM,hg⟩ := residual_tight hr hS.le (by norm_num [S]) δ hd
  obtain ⟨C,hC⟩ := (tendsto_pow_const_div_const_pow_of_one_lt 3 hS).bddAbove_range
  refine ⟨max C 0 * M, mul_nonneg (le_max_right _ _) hM, ?_⟩
  filter_upwards [hg, eventually_ge_atTop (2:ℕ)] with n hn hn'
  refine hn.trans_le (fraction_mono ?_)
  intro A hA hw
  let h := residual n r (matchingCount A)
  obtain ⟨j,hj,hjn,he,_⟩ := orderMax_attained hn' (orderError n h (uRef n r))
  rw [(matching_maxima hn' (by omega : 2 ≤ r) (matchingCount_pos (by omega) hA)).2, he]
  refine (scaledVirial_bound (by omega : 2 ≤ r) hj hjn h).trans ?_
  have hc : (j:ℝ)^3 / S^j ≤ max C 0 := (hC (Set.mem_range_self j)).trans (le_max_left _ _)
  have hp : 0 < S := zero_lt_one.trans hS
  have hg' : S^j * |coeff n h j| ≤ wt n S h :=
    single_le_sum (f := fun k => S^k * |coeff n h k|) (fun _ _ => by positivity)
      (mem_range_succ_iff.mpr hjn)
  refine (mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hc) (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg'.trans hw) (le_max_right _ _)

end Virial.RandomMatching
