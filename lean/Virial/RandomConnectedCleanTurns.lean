import Virial.RandomConnectedRecurrence

/-!
# Unnormalized alternating clean turns at arbitrary depth
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

variable (G : Layout) (f : E → ℝ)

def iterate : ℕ → Bool → E → ℝ
  | 0, _ => f
  | j+1, s => branch G s (iterate j (!s))

def rows (j : ℕ) (s : Bool) := gather G s (iterate G f j (!s))

theorem zero_sum (hz : ∑ e, f e = 0) (j : ℕ) (s : Bool) :
    ∑ e, iterate G f j s e = 0 := by
  induction j generalizing s with
  | zero => exact hz
  | succ j ih => rw [iterate,branch_total,ih,mul_zero]

theorem rows_zero (hz : ∑ e, f e = 0) (j : ℕ) (s : Bool) :
    ∑ i, rows G f j s i = 0 := by
  rw [rows,gather_total,zero_sum G f hz]

theorem row_step (j : ℕ) (s : Bool) :
    rows G f (j+2) (!s) =
      fun i => cross G s (rows G f (j+1) s) i - 2 * rows G f j (!s) i := by
  funext i
  have he (v : E → ℝ) (t : Bool) :
      gather G t (branch G t v) i = 2 * gather G t v i := by
    have hs (u w : E → ℝ) : gather G t (fun e => u e - w e) i =
        gather G t u i - gather G t w i := by simp only [gather,sum_sub_distrib]
    unfold branch
    rw [hs,gather_lift]
    ring
  have hs (u w : E → ℝ) : gather G (!s) (fun e => u e - w e) i =
      gather G (!s) u i - gather G (!s) w i := by simp only [gather,sum_sub_distrib]
  simp only [rows,Bool.not_not]
  rw [iterate]
  change gather G (!s) (fun e => liftRow G s (gather G s (iterate G f (j+1) (!s))) e -
    iterate G f (j+1) (!s) e) i = _
  rw [hs]
  congr 1
  rw [iterate,he,Bool.not_not]

variable {G f} {S b : ℝ}

theorem energy_growth (h : Bound G S) (h9 : S ≤ 9) (hb : S*b = (b+2)^2)
    (hb' : 2 < b) (hz : ∑ e, f e = 0) (hn : size f ≤ 1)
    (j : ℕ) (s : Bool) :
    quadratic G S s (rows G f (j+1) s) (rows G f j (!s)) ≤ 606*b^j := by
  induction j generalizing s with
  | zero =>
    have hx : size (rows G f 1 s) ≤ 12 :=
      (gather_size G s (branch G (!s) f)).trans (by linarith only [branch_size G (!s) f,hn])
    have hy : size (rows G f 0 (!s)) ≤ 3 :=
      (gather_size G (!s) f).trans (by linarith only [hn])
    refine (upper h (rows_zero G f hz 1 s) (rows G f 0 (!s)) s).trans ?_
    rw [pow_zero,mul_one]
    linarith only [hx,hy,mul_le_mul_of_nonneg_right h9 (size_nn (rows G f 1 s)),
      mul_le_mul_of_nonneg_right h9 (size_nn (rows G f 0 (!s)))]
  | succ j ih =>
    have ht := propagate h hb hb' (rows_zero G f hz (j+1) (!s)) (rows G f j s) (!s)
    have hs := row_step G f j (!s)
    simp only [Bool.not_not] at ht hs
    have hh := ih (!s)
    rw [Bool.not_not] at hh
    rw [hs]
    refine ht.trans ((mul_le_mul_of_nonneg_left hh (by linarith)).trans_eq ?_)
    rw [pow_succ]; ring


theorem row_growth {β : ℝ} (h : Bound G S) (h0 : 121/14 < S) (h9 : S ≤ 9)
    (hb : S*β^2 = (β^2+2)^2) (hh : 9/5 ≤ β)
    (hz : ∑ e, f e = 0) (hn : size f ≤ 1)
    (j : ℕ) (s : Bool) (i : V) :
    |rows G f j s i| ≤ 32*β^j := by
  have hp : 1 ≤ β := by linarith
  have hβ : 0 < β := by linarith
  have hx := coord (rows G f j s) i
  have hu : size (rows G f j s) ≤ 1024*(β^2)^j := by
    cases j with
    | zero =>
      have ha : size (rows G f 0 s) ≤ 3*size f := gather_size G s f
      rw [pow_zero,mul_one]
      linarith
    | succ j =>
      have hb' : 2 < β^2 := by nlinarith
      have ha := (lower h (rows_zero G f hz j (!s)) (rows G f (j+1) s) s).trans
        (energy_growth h h9 hb hb' hz hn j s)
      have hn0 := mul_le_mul_of_nonneg_right h0.le (size_nn (rows G f (j+1) s))
      have ht := mul_le_mul_of_nonneg_left (show 1 ≤ β^2 by nlinarith) (show 0 ≤ (β^2)^j by positivity)
      rw [pow_succ]
      linarith only [ha,hn0,ht,show 0 ≤ (β^2)^j by positivity]
  rw [← pow_mul,mul_comm 2 j,pow_mul] at hu
  have ht : 0 ≤ 32*β^j := by positivity
  nlinarith only [ht,hx.trans hu,sq_abs (rows G f j s i)]

theorem clean_growth {β : ℝ} (h : Bound G S) (h0 : 121/14 < S) (h9 : S ≤ 9)
    (hb : S*β^2 = (β^2+2)^2) (hh : 9/5 ≤ β)
    (hz : ∑ e, f e = 0) (hn : size f ≤ 1)
    (j : ℕ) (s : Bool) (e : E) :
    |iterate G f j s e| ≤ 42*β^j := by
  induction j generalizing s with
  | zero =>
    rw [iterate,pow_zero,mul_one]
    nlinarith only [(coord f e).trans hn,sq_abs (f e)]
  | succ j ih =>
    rw [iterate,branch]
    refine (abs_sub _ _).trans ((add_le_add
      (row_growth h h0 h9 hb hh hz hn j s ((G s).symm e).1) (ih (!s))).trans ?_)
    have hβ : 0 < β := by linarith
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ β^j by positivity),
      show 0 ≤ β^j by positivity]

end Window
end Virial.RandomMatching.Connected
