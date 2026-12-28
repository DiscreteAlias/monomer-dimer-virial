import Virial.RandomCutoff
import Virial.RandomCenterScale

/-!
# The cubic logarithmic window

The cycle bound of Dumitriu and Zhu, Theorem 2.10 (arXiv:2008.11760),
uses half-length h. At degree three the error factor is √h 2^(3h)/(3n).
This file proves decay of the factor, coverage of the moving center and
the comparison of two deterministic errors with the lattice scale.
It uses no distributional estimate.
-/

noncomputable section
open Filter Topology
namespace Virial.RandomMatching

def cubicSlope : ℝ := 13 / (20 * Real.log 2)

theorem cubicSlope_pos : 0 < cubicSlope := by
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold cubicSlope
  positivity

theorem cubicSlope_range :
    1 / Real.log 3 < cubicSlope ∧ cubicSlope < 2 / (3 * Real.log 2) ∧
    cubicSlope < 1 / Real.log ((3:ℝ)-1) := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hq := Real.log_pos (by norm_num : (1:ℝ) < 3)
  have h := Real.log_lt_log (by norm_num : (0:ℝ) < 2^20)
    (by norm_num : (2:ℝ)^20 < 3^13)
  rw [Real.log_pow,Real.log_pow] at h
  norm_num at h
  unfold cubicSlope
  rw [show (3:ℝ)-1 = 2 by norm_num]
  refine ⟨(div_lt_div_iff₀ hq (by positivity)).mpr ?_,
    (div_lt_div_iff₀ (by positivity) (by positivity)).mpr ?_,
    (div_lt_div_iff₀ (by positivity) hp).mpr ?_⟩ <;> linarith

/-- The number of edges, before conversion to half-length. -/
abbrev cubicCut (n : ℕ) := logCut cubicSlope n

def cubicTVRate (n : ℕ) : ℝ :=
  let h := cubicCut n / 2
  Real.sqrt h * 2^(3*h) / (3 * (n:ℝ))

theorem cubicSlope_sqrt : cubicSlope < 1 / Real.log (Real.sqrt ((2:ℝ)^3)) := by
  rw [Real.log_sqrt (by positivity),Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold cubicSlope
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  linarith

theorem cubicTVRate_tendsto : Tendsto cubicTVRate atTop (𝓝 0) := by
  have hs : 1 < Real.sqrt ((2:ℝ)^3) := by
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hu := cubicSlope_sqrt
  have hg := logCut_geometric cubicSlope_pos hs hu 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall fun n => by unfold cubicTVRate; positivity) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (logCut_grows cubicSlope_pos).eventually (eventually_ge_atTop 2)] with n hn hm
  let m := cubicCut n
  change 2 ≤ m at hm
  have hb : Real.sqrt ((m / 2 : ℕ) : ℝ) ≤ (m:ℝ) := by
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hh : ((m / 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast (show m/2 ≤ m by omega)
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by nlinarith⟩
  have hd : (2:ℝ)^(3*(m/2)) ≤ Real.sqrt ((2:ℝ)^3)^m := by
    calc
      _ = Real.sqrt ((2:ℝ)^3)^(2*(m/2)) := by
        rw [pow_mul, pow_mul (Real.sqrt _), Real.sq_sqrt (by positivity)]
      _ ≤ _ := pow_le_pow_right₀ hs.le (by omega)
  change Real.sqrt ((m / 2 : ℕ) : ℝ) * 2^(3*(m/2)) / (3 * (n:ℝ)) ≤
    (m:ℝ)^1 * Real.sqrt ((2:ℝ)^3)^m / n
  rw [pow_one]
  exact div_le_div₀ (by positivity) (mul_le_mul hb hd (by positivity) (by positivity))
    (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem graphCenter_log_upper {r : ℝ} (hr : 2 < r) :
    ∀ᶠ n : ℕ in atTop, (graphCenter r n - 1) * Real.log r ≤ Real.log n := by
  filter_upwards [(graphCenter_tendsto_atTop hr).eventually (eventually_ge_atTop 3)]
    with n hn
  have hr' : 0 < r := by linarith
  have hp := Real.rpow_pos_of_pos hr' (graphCenter r n - 1)
  have he := graphCenter_eq hr n
  have h : r ^ (graphCenter r n - 1) ≤ (n:ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) hp.le]
  simpa only [Real.log_rpow hr'] using Real.log_le_log hp h

/-- Every fixed-width window about the saddle fits the prefix, eventually. -/
theorem graphCenter_window {r c : ℝ} (hr : 2 < r) (hc : 1 / Real.log r < c) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, 2+b ≤ graphCenter r n ∧ graphCenter r n+b ≤ logCut c n := by
  have hp := Real.log_pos (by linarith : 1 < r)
  have h : 0 < c - 1 / Real.log r := sub_pos.mpr hc
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(graphCenter_tendsto_atTop hr).eventually (eventually_ge_atTop (2+b)),
    graphCenter_log_upper hr,ht.eventually (eventually_ge_atTop ((2+b)/(c-1/Real.log r)))]
    with n hn hu hl
  have hx := (le_div_iff₀ hp).mpr hu
  have hg := (div_le_iff₀ h).mp hl
  have hf : c * Real.log n < (logCut c n:ℝ) + 1 := Nat.lt_floor_add_one _
  rw [show Real.log (n:ℝ) / Real.log r = Real.log (n:ℝ) * (1 / Real.log r) by ring] at hx
  exact ⟨hn, by linarith⟩

theorem cubic_window (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, (cubicCut n)^2 < n ∧ 2+b ≤ graphCenter 3 n ∧
      graphCenter 3 n+b ≤ cubicCut n := by
  filter_upwards [graphCenter_window (by norm_num : (2:ℝ)<3) cubicSlope_range.1 b,
    (logCut_pow_div cubicSlope_pos 2).eventually (gt_mem_nhds zero_lt_one),
    eventually_gt_atTop (0:ℕ)] with n hw hd hn
  have h := (div_lt_one (by positivity : (0:ℝ)<n)).mp hd
  exact ⟨by unfold cubicCut; exact_mod_cast h, hw⟩

end Virial.RandomMatching
