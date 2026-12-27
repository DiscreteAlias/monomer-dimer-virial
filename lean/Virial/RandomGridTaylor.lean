import Virial.RandomGridCollision
import Virial.RandomMomentOps

/-!
# Taylor remainders on a fixed initial segment

The order-j Taylor polynomial for the logarithm is evaluated at actual
matching ratios. A deterministic estimate absorbs the normalization
of the order-j Newton difference, before taking any expectation.
-/

noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching

variable {n r j : ℕ}

def logTaylor (j : ℕ) (x : ℝ) : ℝ :=
  ∑ a ∈ range j, ((-1 : ℝ)^a / (a+1)) * (x-1)^(a+1)

namespace Grid

theorem taylor_remainder (j : ℕ) {x u : ℝ} (hx : |1-x| ≤ u) (hu : u ≤ 1/2) :
    |Real.log x - logTaylor j x| ≤ 2*u^(j+1) := by
  have ht := Real.abs_log_sub_add_sum_range_le (show |1-x| < 1 by linarith) j
  have he : (∑ a ∈ range j, (1-x)^(a+1) / ((a : ℝ)+1)) = -logTaylor j x := by
    rw [logTaylor, ← sum_neg_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [show 1-x = (-1 : ℝ)*(x-1) by ring, mul_pow, pow_succ (-1 : ℝ)]
    ring
  rw [he, sub_sub_cancel, add_comm, ← sub_eq_add_neg] at ht
  refine ht.trans ((div_le_iff₀ (by linarith : 0 < 1-|1-x|)).mpr ?_)
  have h := pow_le_pow_left₀ (abs_nonneg _) hx (j+1)
  have hp : 0 ≤ u^(j+1) := pow_nonneg ((abs_nonneg _).trans hx) _
  nlinarith [mul_le_mul_of_nonneg_left (hx.trans hu) hp]

private theorem diff_le {f : ℕ → ℝ} {C : ℝ} {i : ℕ} (h : ∀ a, i ≤ a → a ≤ i+j → |f a| ≤ C) :
    |diff j f i| ≤ 2^j * C := by
  induction j generalizing i with
  | zero => simpa [diff] using h i le_rfl le_rfl
  | succ k ih =>
    rw [diff]
    refine (abs_sub _ _).trans ?_
    have h1 := ih (i := i+1) (by intro a ha hb; exact h a (by omega) (by omega))
    have h2 := ih (i := i) (by intro a ha hb; exact h a ha (by omega))
    rw [pow_succ]
    linarith

theorem pairLog_remainder (hr : 0 < r) (hn : 0 < n) (hj : j ≤ n)
    (hsmall : 2 * (j : ℝ)^2 / n ≤ 1/2) (p : Pairing n r) :
    |coeff n (pairLog p) j - coeff n (fun i => logTaylor j (pairRatio p i)) j| ≤
      (2^j * 2 * (2*(j : ℝ)^2)^(j+1)) / n := by
  let u := 2 * (j : ℝ)^2 / n
  have ha (i : ℕ) (_ : 0 ≤ i) (hi : i ≤ 0+j) :
      |pairLog p i - logTaylor j (pairRatio p i)| ≤ 2*u^(j+1) := by
    have hh : (i : ℝ)^2 / n ≤ (j : ℝ)^2 / n :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : i ≤ j)) _) (by positivity)
    have hz : 0 ≤ (i : ℝ)^2 / n := by positivity
    refine taylor_remainder j ?_ hsmall
    unfold u
    rw [mul_div_assoc] at hsmall ⊢
    exact (pairRatio_collision hr hn (by omega) (by linarith) p).trans (by linarith)
  have hc : (n.choose j : ℝ) ≤ (n : ℝ)^j := by exact_mod_cast Nat.choose_le_pow n j
  have hnp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [coeff, coeff, ← mul_sub, ← diff_sub, abs_mul, Nat.abs_cast]
  refine (mul_le_mul hc (diff_le ha) (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold u
  rw [div_pow, pow_succ (n : ℝ)]
  field_simp <;> ring

end Grid

theorem tiny_pairLog_taylor (hr : 0 < r) (j : ℕ) :
    Tiny (r := r) (fun n p => coeff n (pairLog p) j -
      coeff n (fun i => logTaylor j (pairRatio p i)) j) := by
  have ht (x : ℝ) : Tendsto (fun n : ℕ => x / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply (tiny_tendsto (ht (2^j * 2 * (2*(j : ℝ)^2)^(j+1)))).mono
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_ge_atTop j,
    (ht (2 * (j : ℝ)^2)).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with n hn hj hs
  exact fun p => (Grid.pairLog_remainder hr hn hj hs.le p).trans (le_abs_self _)

end Virial.RandomMatching
