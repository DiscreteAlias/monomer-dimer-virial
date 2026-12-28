import Virial.RandomSingleExperiment

/-!
# Choosing the depth of the decoder

The public size and matching order suffice. No constant depending on the
unknown base is used by the search.
-/

noncomputable section
open Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse

variable {n r k : ℕ}

/-- An integer depth with a public bound on the tail; for the universal
estimator the recovered cycle lengths are twice this depth. -/
def depth (n r k : ℕ) : ℕ :=
  Nat.findGreatest (fun m => price ((m:ℝ)+1) n r k m ≤ 1 / ((m:ℝ)+1)) (k/2)

theorem depth_le (n r k : ℕ) : 2 * depth n r k ≤ k := by
  have h : depth n r k ≤ k/2 := Nat.findGreatest_le _
  omega

theorem public_gap (hr : 3 ≤ r) (hk : 2*k ≤ n) : (n : ℝ) ≤ gap n r k := by
  have h : 2*(k:ℝ) ≤ n := by exact_mod_cast hk
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  unfold gap
  nlinarith [mul_nonneg (sub_nonneg.mpr (show (1:ℝ) ≤ r by linarith)) (sub_nonneg.mpr h)]

variable {l : Filter ℕ} {k' : ℕ → ℕ}

theorem sublinear_range (hr : 3 ≤ r) (hl : l ≤ atTop)
    (hk : Tendsto (fun n => (k' n:ℝ) / n) l (𝓝 0)) :
    ∀ᶠ n in l, k' n ≤ n ∧ 0 < gap n r (k' n) ∧
      0 ≤ scale n r (k' n) ∧ scale n r (k' n) ≤ (k' n : ℝ) / n := by
  filter_upwards [(eventually_ge_atTop 1).filter_mono hl,
    hk.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [div_lt_iff₀ hn'] at h
  have hu : 2 * k' n ≤ n := by exact_mod_cast (show 2 * (k' n:ℝ) ≤ n by linarith)
  have hg := public_gap hr hu
  have hp := hn'.trans_le hg
  refine ⟨by omega, hp, div_nonneg (Nat.cast_nonneg _) hp.le, ?_⟩
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hn' hg

theorem scale_zero (hr : 3 ≤ r) (hl : l ≤ atTop)
    (hk : Tendsto (fun n => (k' n:ℝ) / n) l (𝓝 0)) :
    Tendsto (fun n => scale n r (k' n)) l (𝓝 0) := by
  have h := sublinear_range hr hl hk
  exact squeeze_zero' (h.mono (fun _ ht => ht.2.2.1)) (h.mono (fun _ ht => ht.2.2.2)) hk

theorem depth_grows (hr : 3 ≤ r) (hl : l ≤ atTop)
    (hg : Tendsto k' l atTop)
    (hk : Tendsto (fun n => (k' n:ℝ) / n) l (𝓝 0)) :
    Tendsto (fun n => depth n r (k' n)) l atTop := by
  refine tendsto_atTop.2 fun m => ?_
  let S : ℝ := (m:ℝ)+1
  have he : Tendsto (fun n => price S n r (k' n) m) l (𝓝 0) := by
    simpa only [price,mul_zero] using
      ((scale_zero hr hl hk).const_mul S).const_mul (S^(2*m))
  filter_upwards [tendsto_atTop.1 hg (2*m), he.eventually
    (gt_mem_nhds (show 0 < 1/S by unfold S; positivity))] with n hn hp
  unfold depth
  exact Nat.le_findGreatest (by omega) hp.le

theorem depth_price (hr : 3 ≤ r) (hl : l ≤ atTop)
    (hg : Tendsto k' l atTop)
    (hk : Tendsto (fun n => (k' n:ℝ) / n) l (𝓝 0))
    {S : ℝ} (hS : 1 ≤ S) :
    Tendsto (fun n => price S n r (k' n) (depth n r (k' n))) l (𝓝 0) := by
  have hd := depth_grows hr hl hg hk
  obtain ⟨a,ha⟩ := exists_nat_gt S
  have hu : Tendsto (fun n => 1 / ((depth n r (k' n):ℝ)+1)) l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hd
  have hp : 0 < S := by linarith
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [sublinear_range hr hl hk] with n hn
    have h := hn.2.2.1
    unfold price
    positivity
  filter_upwards [sublinear_range hr hl hk, tendsto_atTop.1 hd (a+1)] with n hn ht
  let m := depth n r (k' n)
  have hm : a+1 ≤ m := ht
  have hu' : price ((m:ℝ)+1) n r (k' n) m ≤ 1 / ((m:ℝ)+1) :=
    (Nat.findGreatest_eq_iff.mp (show depth n r (k' n) = m from rfl)).2.1 (by omega)
  have hs : S ≤ (m:ℝ)+1 := by
    have hv : (a:ℝ) ≤ m := by exact_mod_cast (show a ≤ m by omega)
    linarith
  refine le_trans ?_ hu'
  exact mul_le_mul (pow_le_pow_left₀ hp.le hs _)
    (mul_le_mul_of_nonneg_right hs hn.2.2.1)
    (mul_nonneg hp.le hn.2.2.1) (by positivity)

end Virial.RandomMatching.Inverse
