import Virial.RandomGraphInventory
import Virial.RandomUniversalTail
import Virial.RandomUniversalScale

/-!
# The entire upper tail of graph errors

For every fixed r ≥ 3 and c log r > 1, the sum of the graph error
majorants beyond c log n is negligible relative to the graph scale.
The proof uses a subcritical weight on the initial segment and a
separate global bound up to the perfect matching order.
-/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching

variable {r n m d : ℕ} {c T : ℝ}

private theorem order_weight_decrease {k : ℕ} (ht : 1 < T)
    (hm : 1 ≤ (m:ℝ)*(T-1)) (hk : m ≤ k) :
    (k:ℝ) / T^k ≤ (m:ℝ) / T^m := by
  have ht₀ := zero_lt_one.trans ht
  induction k with
  | zero =>
    have h : m = 0 := by omega
    rw [h]
  | succ k ih =>
    by_cases h : m = k+1
    · rw [h]
    have hmk : m ≤ k := by omega
    refine le_trans ?_ (ih hmk)
    rw [Nat.cast_succ, pow_succ, div_le_iff₀ (by positivity : (0:ℝ) < T^k * T),
      ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    have h' : 1 ≤ (k:ℝ)*(T-1) := hm.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmk) (sub_nonneg.mpr ht.le))
    linarith

private theorem last_orders (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, n/d < k →
      2 * (k:ℝ) ≤ (1/(n:ℝ)) * (101/100:ℝ)^k := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ) < 101/100)
  have hd' : (0:ℝ) < d := by positivity
  obtain ⟨b,hb⟩ := eventually_atTop.mp
    (ht.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/(2*d))))
  filter_upwards [eventually_ge_atTop (b * d), eventually_gt_atTop (0:ℕ)] with n hn hn'
  intro k hk
  have hn₀ : 0 < (n:ℝ) := by positivity
  have hk' := ((Nat.le_div_iff_mul_le hd).mpr hn).trans hk.le
  have hkn : (n:ℝ) ≤ (k:ℝ) * d := by
    have h : n < k * d := lt_of_not_ge fun h => (not_le.mpr hk) ((Nat.le_div_iff_mul_le hd).mpr h)
    exact_mod_cast h.le
  have h₁ : (k:ℝ)^2 ≤ (1/(2*d:ℝ)) * (101/100:ℝ)^k :=
    (div_le_iff₀ (by positivity)).mp (hb k hk').le
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity : (0:ℝ)<2*d)] at h₁
  rw [div_mul_eq_mul_div, le_div_iff₀ hn₀, one_mul]
  linarith only [h₁, mul_le_mul_of_nonneg_left hkn (Nat.cast_nonneg (α := ℝ) k)]

theorem graphBeyond_bound (ht : 1 < T) (hm : 1 ≤ (m:ℝ)*(T-1))
    (hl : ∀ k : ℕ, n/d < k → 2 * (k:ℝ) ≤ (1/(n:ℝ)) * (101/100:ℝ)^k)
    (p : Pairing n r) :
    graphBeyond m p ≤
      2 * ((m:ℝ) / T^m) * logBlock r T (n/d) (pairGraph p) +
      (1/(n:ℝ)) * wt n (101/100) (sampleLog p) := by
  have ht₀ := zero_lt_one.trans ht
  let c := fun k => |coeff n (sampleLog p) k|
  let u := 2 * ((m:ℝ) / T^m)
  let v := 1/(n:ℝ)
  let A := fun k : ℕ => if k ≤ n/d then T^k * c k else 0
  let B := fun k : ℕ => (101/100:ℝ)^k * c k
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have hc (k : ℕ) : 0 ≤ c k := abs_nonneg _
  have h₁ : ∑ k ∈ Icc (m+1) n, A k ≤ logBlock r T (n/d) (pairGraph p) := by
    unfold A
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => mul_nonneg (by positivity) (hc k))
    intro k hk
    exact mem_range_succ_iff.mpr (mem_filter.mp hk).2
  have h₂ : ∑ k ∈ Icc (m+1) n, B k ≤ wt n (101/100) (sampleLog p) := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => mul_nonneg (by positivity) (hc k))
    intro k hk
    exact mem_range_succ_iff.mpr (mem_Icc.mp hk).2
  calc
    _ ≤ ∑ k ∈ Icc (m+1) n, (u * A k + v * B k) := by
      unfold graphBeyond
      refine sum_le_sum fun k hk => ?_
      change 2 * (k:ℝ) * c k ≤ _
      by_cases h : k ≤ n/d
      · have hw := (div_le_iff₀ (by positivity : (0:ℝ) < T^k)).mp
          (order_weight_decrease ht hm ((Nat.le_succ m).trans (mem_Icc.mp hk).1))
        have hl' : 2 * (k:ℝ) ≤ u * T^k := by
          unfold u
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hw (by norm_num)
        refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hv (mul_nonneg (by positivity) (hc k))))
        rw [show A k = T^k * c k from if_pos h, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hl' (hc k)
      · rw [show A k = 0 from if_neg h, mul_zero, zero_add]
        unfold B
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hl k (lt_of_not_ge h)) (hc k)
    _ = u * (∑ k ∈ Icc (m+1) n, A k) + v * (∑ k ∈ Icc (m+1) n, B k) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h₁ hu) (mul_le_mul_of_nonneg_left h₂ hv)

theorem graphBeyond_small (hr : 3 ≤ r) (hc : 1 < c * Real.log r)
    {δ a : ℝ} (hd : 0 < δ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, 1-δ < simpleProb n r
      (fun p => graphBeyond (logCut c n) p < a * graphScale r n) := by
  have hr' : (2:ℝ) < r := by exact_mod_cast (show 2 < r by omega)
  have hc₀ := slope_pos_of_center hr' hc
  obtain ⟨T,ht,hu,hα⟩ := graph_subcritical_weight hr' hc
  have ht₀ := zero_lt_one.trans ht
  obtain ⟨d,hd',hb⟩ := subcritical_logBlock hr ht.le hu
  obtain ⟨M,_,hM⟩ := hb (δ/2) (by positivity)
  obtain ⟨N,_,hN⟩ := residual_tight hr
    (by norm_num : (1:ℝ) ≤ 101/100) (by norm_num) (δ/2) (by positivity)
  have hlim := ((graph_tail_negligible hr' hc₀ ht hα 1).const_mul (2*M)).add
    ((graph_prefix_negligible hr' hc₀ 0).const_mul N)
  rw [mul_zero, mul_zero, zero_add] at hlim
  obtain ⟨k,hk⟩ := exists_nat_ge (1/(T-1))
  filter_upwards [hM,hN,last_orders hd',hlim.eventually (gt_mem_nhds ha),
    (logCut_grows hc₀).eventually (eventually_ge_atTop k),
    eventually_ge_atTop r] with n hm hn hl he hcut hs
  let m := logCut c n
  have hm' : 1 ≤ (m:ℝ) * (T-1) :=
    (div_le_iff₀ (sub_pos.mpr ht)).mp (hk.trans (Nat.cast_le.mpr hcut))
  let P := fun A : Adj n => logBlock r T (n/d) A ≤ M
  let Q := fun A : Adj n => wt n (101/100) (logError r A) ≤ N
  let E := fun p : Pairing n r => graphBeyond m p < a * graphScale r n
  have hp : 1-δ/2 < simpleProb n r (fun p => P (pairGraph p)) := by
    rw [simpleProb, pairing_conditional hs P]
    exact hm
  have hq : 1-δ/2 < simpleProb n r (fun p => Q (pairGraph p)) := by
    rw [simpleProb, pairing_conditional hs Q]
    exact hn
  have hh := simpleProb_inter_le hs (fun p => P (pairGraph p)) (fun p => Q (pairGraph p)) E (by
    intro p _ hP hQ
    have h₁ : graphBeyond m p ≤ 2 * ((m:ℝ)/T^m) * M + (1/(n:ℝ)) * N :=
      (graphBeyond_bound ht hm' hl p).trans
        (add_le_add (mul_le_mul_of_nonneg_left hP (by positivity))
          (mul_le_mul_of_nonneg_left hQ (by positivity)))
    refine h₁.trans_lt ((div_lt_iff₀ (graphScale_pos hr' n)).mp ?_)
    refine lt_of_le_of_lt (le_of_eq ?_) he
    change (2 * ((m:ℝ)/T^m) * M + 1 / (n:ℝ) * N) / graphScale r n =
      2 * M * (((m:ℝ)^1 / T^m) / graphScale r n) +
      N * (((m:ℝ)^0 / n) / graphScale r n)
    ring)
  change 1-δ < simpleProb n r E
  linarith only [hp,hq,hh]

end Virial.RandomMatching
