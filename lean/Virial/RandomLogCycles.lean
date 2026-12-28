import Virial.RandomLogEnvelope

/-!
# Geometric comparison for the logarithms of cycle factors

At w^k the single-cycle term of length k is centered. All proper
powers have length at most k/2, so their positive contributions can be
bounded even after dropping the divisibility restriction.
-/

noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching

variable {n r k : ℕ}

def cycleSign (k d : ℕ) : ℝ :=
  if 0 < d ∧ d ∣ k then (-1 : ℝ)^(k/d+1) * (d:ℝ) / k else 0

def cycleLog (c m : ℕ → ℝ) (k : ℕ) : ℝ :=
  (c k - m k) + ∑ d ∈ range (k/2+1), cycleSign k d * c d

theorem cycleSign_le {d : ℕ} (hk : 1 ≤ k) (hd : d ∈ range (k/2+1)) :
    |cycleSign k d| ≤ 1 := by
  unfold cycleSign
  split
  · rw [abs_div, abs_mul, abs_pow]
    have h : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hh := mem_range.mp hd
    simp only [abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
    exact (div_le_one h).mpr (by exact_mod_cast (by omega : d ≤ k))
  · norm_num

private theorem geom_half (d : ℕ) {q : ℝ} (h : 2 ≤ q) :
    (∑ i ∈ range (d+1), q^i) ≤ 2 * q^d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [sum_range_succ, pow_succ]
    nlinarith [show 0 ≤ q^d from pow_nonneg (by linarith) _]

theorem geom_cycle (hr : 3 ≤ r) (k : ℕ) :
    ((r:ℝ)-1)^(k/2) ≤ ((r:ℝ)/2)^k := by
  have h : (3:ℝ) ≤ r := by exact_mod_cast hr
  calc
    _ ≤ (((r:ℝ)/2)^2)^(k/2) := pow_le_pow_left₀ (by linarith)
      (by nlinarith [sq_nonneg ((r:ℝ)-2)]) _
    _ ≤ _ := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by linarith) (by omega)

theorem cycleLog_majorant (hr : 3 ≤ r) (hk : 1 ≤ k)
    (c : Pairing n r → ℕ → ℝ) (m : ℕ → ℝ)
    (hm : pairAvg (fun p => (c p k - m k)^2) ≤ 4 * ((r:ℝ)-1)^k)
    (hc : ∀ d ∈ range (k/2+1), pairAvg (fun p => |c p d|) ≤ 2 * ((r:ℝ)-1)^d) :
    pairAvg (fun p => |cycleLog (c p) m k|) ≤ 6 * ((r:ℝ)/2)^k := by
  have h : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hq : 2 ≤ (r:ℝ)-1 := by linarith
  let b := ((r:ℝ)/2)^k
  have hb : 0 < b := by unfold b; positivity
  have ht : pairAvg (fun p => |c p k - m k|) ≤ 2 * b := by
    rw [pairAvg_le_iff]
    rw [pairAvg_le_iff] at hm
    refine abs_sum_of_squares _ _ (by positivity) (hm.trans ?_)
    have he := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ r-1)
      (by nlinarith [sq_nonneg ((r:ℝ)-2)] : (r:ℝ)-1 ≤ ((r:ℝ)/2)^2) k
    rw [← pow_mul, mul_comm 2, pow_mul] at he
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    change 4 * _ ≤ (2 * ((r:ℝ)/2)^k)^2
    nlinarith
  let u := range (k/2+1)
  have htail : pairAvg (fun p => |∑ d ∈ u, cycleSign k d * c p d|) ≤ 4 * b := by
    calc
      _ ≤ pairAvg (fun p => ∑ d ∈ u, |c p d|) := by
        refine pairAvg_mono fun p => (abs_sum_le_sum_abs _ _).trans ?_
        refine sum_le_sum fun d hd => ?_
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (cycleSign_le hk hd)
      _ ≤ ∑ d ∈ u, 2 * ((r:ℝ)-1)^d := by
        rw [pairAvg_sum u (fun d p => |c p d|)]
        exact sum_le_sum hc
      _ ≤ _ := by
        rw [← mul_sum]
        unfold u b
        linarith [geom_half (k/2) hq, geom_cycle hr k]
  unfold cycleLog
  refine (pairAvg_mono (fun p => abs_add_le (c p k - m k)
    (∑ d ∈ u, cycleSign k d * c p d))).trans ?_
  rw [pairAvg_add]
  exact (add_le_add ht htail).trans (by unfold b; linarith)

/-- Finite mean, variance and coefficient recovery suffice. -/
theorem logMoments_of_cycles (hr : 3 ≤ r) (c : ∀ n, Pairing n r → ℕ → ℝ) (m : ℕ → ℝ)
    (he : RecoversLog r (fun n p => cycleLog (c n p) m))
    (hv : ∀ k : ℕ, 1 ≤ k → ∀ᶠ n in atTop,
        pairAvg (fun p => (c n p k - m k)^2) ≤ 4 * ((r:ℝ)-1)^k)
    (hc : ∀ d : ℕ, ∀ᶠ n in atTop, pairAvg (fun p => |c n p d|) ≤ 2 * ((r:ℝ)-1)^d) :
    LogMoments r (51/50) := by
  apply logMoments_of_pairing hr
  refine pairLogBound_of_recovery hr _ he fun k hk => ?_
  have ha : ∀ᶠ n in atTop, ∀ d ∈ range (k/2+1),
      pairAvg (fun p => |c n p d|) ≤ 2 * ((r:ℝ)-1)^d :=
    (eventually_all_finset _).mpr fun d _ => hc d
  filter_upwards [hv k hk, ha] with n hn hm
  exact cycleLog_majorant hr hk (c n) m hn hm

end Virial.RandomMatching
