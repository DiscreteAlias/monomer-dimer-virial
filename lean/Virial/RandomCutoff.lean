import Virial.RandomCore

/-! Decay of polynomial losses at a logarithmic order cutoff. -/
noncomputable section
open Filter Topology
namespace Virial.RandomMatching

def logCut (c : ℝ) (n : ℕ) : ℕ := ⌊c * Real.log n⌋₊

theorem logCut_grows {c : ℝ} (hc : 0 < c) :
    Tendsto (logCut c) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop ((b:ℝ)/c))] with n hn
  apply Nat.le_floor
  rw [mul_comm]
  exact (div_le_iff₀ hc).mp hn

theorem logCut_pow_small {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (d : ℕ) :
    Tendsto (fun n => (logCut c n:ℝ)^d / (n:ℝ)^s) atTop (𝓝 0) := by
  have ht := ((isLittleO_log_rpow_rpow_atTop (d:ℝ) hs).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (c^d)
  simp only [Function.comp_def, Real.rpow_natCast, mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hlog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hm : (logCut c n:ℝ) ≤ c * Real.log n := Nat.floor_le (by positivity)
  rw [← mul_div_assoc, ← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm _) (by positivity)

theorem logCut_pow_div {c : ℝ} (hc : 0 < c) (d : ℕ) :
    Tendsto (fun n => (logCut c n:ℝ)^d / n) atTop (𝓝 0) := by
  simpa only [Real.rpow_one] using logCut_pow_small hc (show (0:ℝ) < 1 by norm_num) d

theorem logCut_geometric {c q : ℝ} (hc : 0 < c) (hq : 1 < q)
    (hu : c < 1 / Real.log q) (d : ℕ) :
    Tendsto (fun n => (logCut c n:ℝ)^d * q^(logCut c n) / n) atTop (𝓝 0) := by
  have hp := Real.log_pos hq
  have hs : 0 < 1 - c * Real.log q := sub_pos.mpr ((lt_div_iff₀ hp).mp hu)
  have hq' := zero_lt_one.trans hq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (logCut_pow_small hc hs d)
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hm : (logCut c n:ℝ) ≤ c * Real.log n := Nat.floor_le (by positivity)
  have hb : q^(logCut c n) ≤ (n:ℝ)^(c * Real.log q) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq', Real.rpow_def_of_pos hn', Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_left hm hp.le).trans_eq (by ring)
  rw [Real.rpow_sub hn',Real.rpow_one,div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) hn'.le

end Virial.RandomMatching
