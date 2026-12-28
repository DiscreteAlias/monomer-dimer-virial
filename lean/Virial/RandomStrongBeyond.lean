import Virial.RandomGraphInventory
import Virial.RandomStrongTail
import Virial.RandomCriticalMoments
import Virial.RandomCubicScale

/-!
# Suppression of every order past the cubic cutoff

Up to n / 1000000 use the stronger weight. Beyond that interval the
full-grid weight controls the tail, including the last order. No
Poisson approximation is needed in this estimate.
-/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching

private theorem cubic_order_decrease {m k : ℕ} (hm : 5 ≤ m) (hk : m ≤ k) :
    (k:ℝ) / (31/25:ℝ)^k ≤ (m:ℝ) / (31/25:ℝ)^m := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : m = k+1
    · rw [h]
    have hmk : m ≤ k := by omega
    refine le_trans ?_ (ih hmk)
    rw [Nat.cast_succ, pow_succ,
      div_le_iff₀ (by positivity : (0:ℝ) < (31/25:ℝ)^k * (31/25)),
      ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    have h' : (5:ℝ) ≤ k := by exact_mod_cast (hm.trans hmk)
    linarith

private theorem cubic_last_orders :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, n/1000000 < k →
      2 * (k:ℝ) ≤ (1/(n:ℝ)) * (101/100:ℝ)^k := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ) < 101/100)
  obtain ⟨b,hb⟩ := eventually_atTop.mp
    (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2000000)))
  filter_upwards [eventually_ge_atTop (b * 1000000), eventually_gt_atTop (0:ℕ)] with n hn hn'
  intro k hk
  have hn₀ : 0 < (n:ℝ) := by positivity
  have hkn : (n:ℝ) ≤ (k:ℝ) * 1000000 := by
    exact_mod_cast (show n ≤ k * 1000000 by omega)
  have h₁ : (k:ℝ)^2 ≤ (1/2000000) * (101/100:ℝ)^k :=
    (div_le_iff₀ (by positivity)).mp (hb k (by omega)).le
  rw [div_mul_eq_mul_div, le_div_iff₀ hn₀, one_mul]
  linarith only [h₁, mul_le_mul_of_nonneg_left hkn (Nat.cast_nonneg (α := ℝ) k)]

theorem cubic_graphBeyond_bound {n m : ℕ} (hm : 5 ≤ m)
    (hl : ∀ k : ℕ, n/1000000 < k → 2 * (k:ℝ) ≤ (1/(n:ℝ)) * (101/100:ℝ)^k)
    (p : Pairing n 3) :
    graphBeyond m p ≤
      2 * ((m:ℝ) / (31/25:ℝ)^m) * logBlock 3 (31/25) (n/1000000) (pairGraph p) +
      (1/(n:ℝ)) * wt n (101/100) (sampleLog p) := by
  let c := fun k => |coeff n (sampleLog p) k|
  let u := 2 * ((m:ℝ) / (31/25:ℝ)^m)
  let v := 1/(n:ℝ)
  let A := fun k : ℕ => if k ≤ n/1000000 then (31/25:ℝ)^k * c k else 0
  let B := fun k : ℕ => (101/100:ℝ)^k * c k
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have hc (k : ℕ) : 0 ≤ c k := abs_nonneg _
  have h₁ : ∑ k ∈ Icc (m+1) n, A k ≤ logBlock 3 (31/25) (n/1000000) (pairGraph p) := by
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
      by_cases h : k ≤ n/1000000
      · have hw := (div_le_iff₀ (by positivity : (0:ℝ) < (31/25:ℝ)^k)).mp
          (cubic_order_decrease hm ((Nat.le_succ m).trans (mem_Icc.mp hk).1))
        have hl' : 2 * (k:ℝ) ≤ u * (31/25:ℝ)^k := by
          unfold u
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hw (by norm_num)
        refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hv (mul_nonneg (by positivity) (hc k))))
        rw [show A k = (31/25:ℝ)^k * c k from if_pos h, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hl' (hc k)
      · rw [show A k = 0 from if_neg h, mul_zero, zero_add]
        unfold B
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hl k (lt_of_not_ge h)) (hc k)
    _ = u * (∑ k ∈ Icc (m+1) n, A k) + v * (∑ k ∈ Icc (m+1) n, B k) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h₁ hu) (mul_le_mul_of_nonneg_left h₂ hv)

/-- The total tail past the logarithmic cutoff is negligible relative to
the graph scale, unconditionally under the uniform simple cubic law. -/
theorem cubic_graphBeyond {δ a : ℝ} (hd : 0 < δ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, 1-δ < simpleProb n 3
      (fun p => graphBeyond (cubicCut n) p < a * graphScale 3 n) := by
  obtain ⟨M,_,hM⟩ := cubic_logBlock_tight cubic_fixedBlocks (δ/2) (by positivity)
  obtain ⟨N,_,hN⟩ := residual_tight (by decide : 3 ≤ (3:ℕ))
    (by norm_num : (1:ℝ) ≤ 101/100) (by norm_num) (δ/2) (by positivity)
  have ht := ((cubic_tail_negligible 1).const_mul (2*M)).add
    ((cubic_prefix_negligible 0).const_mul N)
  rw [mul_zero, mul_zero, zero_add] at ht
  filter_upwards [hM,hN,cubic_last_orders,ht.eventually (gt_mem_nhds ha),
    (logCut_grows cubicSlope_pos).eventually (eventually_ge_atTop 5),
    eventually_ge_atTop 3] with n hm hn hl he hcut hs
  let P := fun A : Adj n => logBlock 3 (31/25) (n/1000000) A ≤ M
  let Q := fun A : Adj n => wt n (101/100) (logError 3 A) ≤ N
  let T := fun p : Pairing n 3 => graphBeyond (cubicCut n) p < a * graphScale 3 n
  have hp : 1-δ/2 < simpleProb n 3 (fun p => P (pairGraph p)) := by
    rw [simpleProb, pairing_conditional hs P]
    exact hm
  have hq : 1-δ/2 < simpleProb n 3 (fun p => Q (pairGraph p)) := by
    rw [simpleProb, pairing_conditional hs Q]
    exact hn
  have hh := simpleProb_inter_le hs (fun p => P (pairGraph p)) (fun p => Q (pairGraph p)) T (by
    intro p _ hP hQ
    let m := cubicCut n
    have hu : graphBeyond m p ≤ 2 * ((m:ℝ)/(31/25:ℝ)^m) * M + (1/(n:ℝ)) * N :=
      (cubic_graphBeyond_bound hcut hl p).trans
        (add_le_add (mul_le_mul_of_nonneg_left hP (by positivity))
          (mul_le_mul_of_nonneg_left hQ (by positivity)))
    refine hu.trans_lt ((div_lt_iff₀ (graphScale_pos (by norm_num : (2:ℝ)<3) n)).mp ?_)
    refine lt_of_le_of_lt (le_of_eq ?_) he
    change (2 * ((m:ℝ)/(31/25:ℝ)^m) * M + 1 / (n:ℝ) * N) / graphScale 3 n =
      2 * M * (((m:ℝ)^1 / (31/25:ℝ)^m) / graphScale 3 n) +
      N * (((m:ℝ)^0 / n) / graphScale 3 n)
    ring)
  change 1-δ < simpleProb n 3 T
  linarith only [hp,hq,hh]

end Virial.RandomMatching
