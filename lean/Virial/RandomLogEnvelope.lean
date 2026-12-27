import Virial.RandomLogTransfer

/-!
# From cycle estimates to the geometric pairing bound

The coefficient of w(z)^k at z^j is binomial(j-1,k-1)/r^j when
w(z) = z/(r-z), k > 0. We use Pascal's identity to bound the resulting
finite sum by a binomial expansion. This leaves slack for every fixed
coefficient error tending to zero.
-/

noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching

def logPull (r : ℕ) (L : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ range j, ((j-1).choose k : ℝ) / (r:ℝ)^j * L (k+1)

variable {n r j : ℕ}

theorem logPull_majorant (hr : 3 ≤ r) (L : Pairing n r → ℕ → ℝ)
    (h : ∀ k ∈ range j, pairAvg (fun p => |L p (k+1)|) ≤
      6 * ((r:ℝ)/2)^(k+1)) :
    pairAvg (fun p => |logPull r (L p) j|) ≤ 6 * (5/6:ℝ)^j := by
  cases j with
  | zero => norm_num [logPull]
  | succ j =>
    have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
    have hr0 : (0:ℝ) < r := by linarith
    let a (k : ℕ) : ℝ := (j.choose k : ℝ) / (r:ℝ)^(j+1)
    have ha (k : ℕ) : 0 ≤ a k := by unfold a; positivity
    have hx : (1:ℝ)/(r:ℝ) ≤ 1/3 := by rw [div_le_div_iff₀ hr0 (by norm_num)]; linarith
    calc
      _ ≤ pairAvg (fun p => ∑ k ∈ range (j+1), a k * |L p (k+1)|) := by
        refine pairAvg_mono fun p => ?_
        unfold logPull
        refine (abs_sum_le_sum_abs _ _).trans_eq ?_
        refine sum_congr rfl fun k _ => ?_
        change |a k * L p (k+1)| = _
        rw [abs_mul, abs_of_nonneg (ha k)]
      _ ≤ ∑ k ∈ range (j+1), a k * (6 * ((r:ℝ)/2)^(k+1)) := by
        rw [pairAvg_sum _ (fun k p => a k * |L p (k+1)|)]
        refine sum_le_sum fun k hk => ?_
        rw [pairAvg_mul]
        exact mul_le_mul_of_nonneg_left (h k hk) (ha k)
      _ = 3 * ((r:ℝ)/2 + 1)^j / (r:ℝ)^j := by
        rw [add_pow, mul_sum, sum_div]
        refine sum_congr rfl fun k _ => ?_
        unfold a
        rw [one_pow, pow_succ, pow_succ]
        field_simp
        ring
      _ = 3 * (1/2 + 1/(r:ℝ))^j := by
        rw [mul_div_assoc, ← div_pow, add_div, div_right_comm, div_self hr0.ne']
      _ ≤ 3 * (5/6:ℝ)^j := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) _) (by norm_num)
      _ ≤ _ := by rw [pow_succ]; nlinarith [show (0:ℝ) ≤ (5/6:ℝ)^j by positivity]

/-- The error may be controlled separately at each order. -/
def RecoversLog (r : ℕ) (L : ∀ n, Pairing n r → ℕ → ℝ) : Prop :=
  ∀ j, Tendsto (fun n => pairAvg (fun p : Pairing n r =>
    |coeff n (pairLog p) j - logPull r (L n p) j|)) atTop (𝓝 0)

theorem pairLogBound_of_recovery (hr : 3 ≤ r)
    (L : ∀ n, Pairing n r → ℕ → ℝ) (he : RecoversLog r L)
    (hm : ∀ k : ℕ, 1 ≤ k → ∀ᶠ n in atTop,
        pairAvg (fun p => |L n p k|) ≤ 6 * ((r:ℝ)/2)^k) :
    PairLogBound r := by
  intro j
  have h1 : ∀ᶠ n in atTop, ∀ k ∈ range j, pairAvg (fun p => |L n p (k+1)|) ≤
      6 * ((r:ℝ)/2)^(k+1) :=
    (eventually_all_finset _).mpr fun k _ => hm (k+1) (by omega)
  filter_upwards [h1, (he j).eventually (gt_mem_nhds
    (by positivity : (0:ℝ) < 3 * (10/11:ℝ)^j))] with n hn hε
  have h2 := logPull_majorant hr (L n) hn
  have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/6)
    (by norm_num : (5/6:ℝ) ≤ 10/11) j
  calc
    _ ≤ pairAvg (fun p : Pairing n r => |coeff n (pairLog p) j - logPull r (L n p) j| +
        |logPull r (L n p) j|) := by
      refine pairAvg_mono fun p => ?_
      refine le_trans ?_ (abs_add_le _ _)
      rw [sub_add_cancel]
    _ ≤ _ := by
      rw [pairAvg_add]
      exact (add_le_add hε.le h2).trans (by linarith)

end Virial.RandomMatching
