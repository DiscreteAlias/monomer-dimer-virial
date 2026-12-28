import Virial.RandomPositivity
import Virial.RandomLattice

/-!
# Logarithmic block bounds below the critical radius

Use √(r−1), the natural growth rate after centering, throughout the
binomial pullback. The constants and the summable majorant are uniform
in the order. The threshold in n may still depend on the order.
-/

noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching

variable {n r j k : ℕ}

private theorem half_range_bound (d : ℕ) {q : ℝ} (h : 2 ≤ q) :
    (∑ i ∈ range (d+1), q^i) ≤ 2 * q^d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [sum_range_succ, pow_succ]
    nlinarith [show 0 ≤ q^d from pow_nonneg (by linarith) _]

theorem critical_cycle_bound (hr : 3 ≤ r) (hk : 1 ≤ k)
    (c : Pairing n r → ℕ → ℝ) (m : ℕ → ℝ)
    (hm : pairAvg (fun p => (c p k - m k)^2) ≤ 4 * ((r:ℝ)-1)^k)
    (hc : ∀ d ∈ range (k/2+1), pairAvg (fun p => |c p d|) ≤ 2 * ((r:ℝ)-1)^d) :
    pairAvg (fun p => |cycleLog (c p) m k|) ≤ 6 * Real.sqrt ((r:ℝ)-1)^k := by
  have h : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hq : 2 ≤ (r:ℝ)-1 := by linarith
  let u := Real.sqrt ((r:ℝ)-1)
  have hu : 1 < u := Real.lt_sqrt_of_sq_lt (by linarith)
  have hu' := zero_lt_one.trans hu
  have he : u^2 = (r:ℝ)-1 := Real.sq_sqrt (by linarith)
  have ht : pairAvg (fun p => |c p k - m k|) ≤ 2 * u^k := by
    rw [pairAvg_le_iff]
    rw [pairAvg_le_iff] at hm
    refine abs_sum_of_squares _ _ (by positivity) (hm.trans_eq ?_)
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, he]
    norm_num
  have hg : ((r:ℝ)-1)^(k/2) ≤ u^k := by
    rw [← he, ← pow_mul]
    exact pow_le_pow_right₀ hu.le (by omega)
  let D := range (k/2+1)
  have htail : pairAvg (fun p => |∑ d ∈ D, cycleSign k d * c p d|) ≤ 4 * u^k := by
    calc
      _ ≤ pairAvg (fun p => ∑ d ∈ D, |c p d|) := by
        refine pairAvg_mono fun p => (abs_sum_le_sum_abs _ _).trans ?_
        refine sum_le_sum fun d hd => ?_
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (cycleSign_le hk hd)
      _ ≤ ∑ d ∈ D, 2 * ((r:ℝ)-1)^d := by
        rw [pairAvg_sum D (fun d p => |c p d|)]
        exact sum_le_sum hc
      _ ≤ _ := by
        rw [← mul_sum]
        unfold D
        linarith [half_range_bound (k/2) hq]
  unfold cycleLog
  refine (pairAvg_mono (fun p => abs_add_le (c p k - m k)
    (∑ d ∈ D, cycleSign k d * c p d))).trans ?_
  rw [pairAvg_add]
  exact (add_le_add ht htail).trans (by unfold u; linarith)

theorem critical_pull_bound (hr : 3 ≤ r) (L : Pairing n r → ℕ → ℝ)
    (h : ∀ k ∈ range j, pairAvg (fun p => |L p (k+1)|) ≤
      6 * Real.sqrt ((r:ℝ)-1)^(k+1)) :
    pairAvg (fun p => |logPull r (L p) j|) ≤ 6 * latticeTheta r ^ j := by
  cases j with
  | zero => norm_num [logPull]
  | succ j =>
    have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
    have hr0 : (0:ℝ) < r := by linarith
    let a (k : ℕ) : ℝ := (j.choose k : ℝ) / (r:ℝ)^(j+1)
    let u := Real.sqrt ((r:ℝ)-1)
    have hu : 0 ≤ u := Real.sqrt_nonneg _
    have ha (k : ℕ) : 0 ≤ a k := by unfold a; positivity
    calc
      _ ≤ pairAvg (fun p => ∑ k ∈ range (j+1), a k * |L p (k+1)|) := by
        refine pairAvg_mono fun p => ?_
        unfold logPull
        refine (abs_sum_le_sum_abs _ _).trans_eq ?_
        refine sum_congr rfl fun k _ => ?_
        change |a k * L p (k+1)| = _
        rw [abs_mul, abs_of_nonneg (ha k)]
      _ ≤ ∑ k ∈ range (j+1), a k * (6 * u^(k+1)) := by
        rw [pairAvg_sum _ (fun k p => a k * |L p (k+1)|)]
        refine sum_le_sum fun k hk => ?_
        rw [pairAvg_mul]
        exact mul_le_mul_of_nonneg_left (h k hk) (ha k)
      _ = 6 * u * (u+1)^j / (r:ℝ)^(j+1) := by
        rw [add_pow, mul_sum, sum_div]
        refine sum_congr rfl fun k _ => ?_
        unfold a
        rw [one_pow,pow_succ u]
        ring
      _ ≤ 6 * (u+1) * (u+1)^j / (r:ℝ)^(j+1) := by gcongr; linarith
      _ = _ := by
        change _ = 6 * ((1+u) / (r:ℝ))^(j+1)
        rw [div_pow,add_comm (1:ℝ),pow_succ (u+1)]
        ring

theorem critical_pair_moment (hr : 3 ≤ r) (j : ℕ) :
    ∀ᶠ n in atTop, pairAvg (fun p : Pairing n r =>
      |coeff n (pairLog p) j|) ≤ 7 * latticeTheta r ^ j := by
  let L := fun n (p : Pairing n r) => cycleLog (circuitCount p) (center r)
  have hv (k : ℕ) (hk : 1 ≤ k) :
      ∀ᶠ n in atTop, pairAvg (fun p => |L n p k|) ≤ 6 * Real.sqrt ((r:ℝ)-1)^k := by
    have hp (d : ℕ) : 0 < ((r:ℝ)-1)^d :=
      pow_pos (by exact sub_pos.mpr (by exact_mod_cast (by omega : 1 < r))) _
    have hm : ∀ᶠ n in atTop, ∀ d ∈ range (k/2+1),
        pairAvg (fun p : Pairing n r => |circuitCount p d|) ≤ 2 * ((r:ℝ)-1)^d := by
      refine (eventually_all_finset _).mpr fun d _ => ?_
      have he := (cMean_limit hr d).eventually (gt_mem_nhds
        (by linarith [hp d, center_le hr d] : center r d < 2 * ((r:ℝ)-1)^d))
      filter_upwards [he] with n hn
      simp only [abs_of_nonneg (circuitCount_nonneg _ _)]
      exact hn.le
    have hvar := (circuit_variance_limit hr k).eventually (gt_mem_nhds
      (by linarith [hp k, center_le hr k] : center r k < 4 * ((r:ℝ)-1)^k))
    filter_upwards [hm,hvar] with n hn h
    exact critical_cycle_bound hr hk (fun p => circuitCount p) (center r) h.le hn
  have h₁ : ∀ᶠ n in atTop, ∀ k ∈ range j, pairAvg (fun p => |L n p (k+1)|) ≤
      6 * Real.sqrt ((r:ℝ)-1)^(k+1) :=
    (eventually_all_finset _).mpr fun k _ => hv (k+1) (by omega)
  have ht := latticeTheta_pos (by exact_mod_cast (show 2 < r by omega) : (2:ℝ)<r)
  have he : RecoversLog r L := recoversLog hr
  filter_upwards [h₁,(he j).eventually (gt_mem_nhds (pow_pos ht j))] with n hn hε
  have h₂ := critical_pull_bound hr (L n) hn
  calc
    _ ≤ pairAvg (fun p : Pairing n r => |coeff n (pairLog p) j - logPull r (L n p) j| +
        |logPull r (L n p) j|) := by
      refine pairAvg_mono fun p => ?_
      refine le_trans ?_ (abs_add_le _ _)
      rw [sub_add_cancel]
    _ ≤ _ := by rw [pairAvg_add]; linarith

theorem subcritical_logMoments (hr : 3 ≤ r) {S : ℝ} (hs : 0 ≤ S)
    (hu : S * latticeTheta r < 1) : LogMoments r S := by
  have ht := latticeTheta_pos (by exact_mod_cast (show 2 < r by omega) : (2:ℝ)<r)
  have hnorm : ‖S * latticeTheta r‖ < 1 := by
    rwa [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hs ht.le)]
  refine ⟨fun j => 7 * Real.exp (2*(r:ℝ)^2) * (S*latticeTheta r)^j,
    fun _ => by positivity, (summable_geometric_of_norm_lt_one hnorm).mul_left _, ?_⟩
  intro j
  filter_upwards [critical_pair_moment hr j, eventually_ge_atTop (4*r)] with n hm hn
  have h := PairSwitch.simplicity_exp_bound (by omega : 0 < r) hn
  have hx := mean_transfer (Real.exp_pos _) h
    (fun A => |coeff n (logError r A) j|) (fun p => |coeff n (pairLog p) j|)
    (fun p hp => congrArg (fun f => |coeff n f j|) (pairLog_simple hp).symm)
    (fun p => abs_nonneg _) (by positivity : (0:ℝ) ≤ 7 * latticeTheta r ^ j)
    ((pairAvg_le_iff _ _).mp hm)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hx (pow_nonneg hs j)).trans_eq ?_
  rw [Real.exp_neg, div_inv_eq_mul, mul_pow S]
  ring

theorem cubic_fixedBlocks : FixedBlocks 3 (1241/1000) := by
  apply fixedBlocks_of_moments (by norm_num)
  apply subcritical_logMoments (by decide) (by norm_num)
  norm_num [latticeTheta]
  have h : Real.sqrt 2 < 1415/1000 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith

end Virial.RandomMatching
