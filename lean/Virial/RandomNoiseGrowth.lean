import Virial.RandomNoiseKernel

/-! A smaller logarithmic window leaves a power of the sample size for fluctuations of the mask. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {n r m : ℕ} {A C : ℝ}

def width (r : ℕ) (A : ℝ) := 1/(168*Real.log (envelope r A))

def root8 (n : ℕ) := Real.sqrt (Real.sqrt (Real.sqrt n))
def tolerance (n : ℕ) := root8 n ^ 6

theorem root_eight (n : ℕ) : root8 n ^ 8 = (n:ℝ) := by
  unfold root8
  rw [show 8 = 2*(2*2) from rfl,pow_mul,Real.sq_sqrt (by positivity),
    pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]

theorem width_pos (r : ℕ) (ha : 0 ≤ A) : 0 < width r A := by
  have hb := one_base r ha
  have hc : 1 < envelope r A := by unfold envelope; linarith
  have hp := Real.log_pos hc
  unfold width
  positivity

theorem root_top : Tendsto root8 atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_sqrt_atTop.comp cast_top))

theorem window (ha : 0 ≤ A) (he : C = envelope r A)
    (hn : C^168 ≤ (n:ℝ)) (hm : 2*(m:ℝ) ≤ width r A * Real.log n) :
    Budget n r m A (C^(4*m+1)) ∧ (C^(4*m+1))^7 ≤ root8 n ∧
      A * tolerance n ≤ n ∧ 1 ≤ tolerance n := by
  have hb := one_base r ha
  have hc : 1 < C := by rw [he]; unfold envelope; linarith
  have hp := zero_lt_one.trans hc
  have hl := Real.log_pos hc
  have hn' : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hn
  have ht := Real.log_le_log (by positivity) hn
  rw [Real.log_pow] at ht
  push_cast at ht
  rw [width,← he,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)] at hm
  have hw : 2*(m:ℝ) ≤ 1/(42*Real.log C) * Real.log n := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
    linarith [mul_nonneg (Nat.cast_nonneg m) hl.le]
  have b := (window_budget ha he ((pow_le_pow_right₀ hc.le (by decide : 42 ≤ 168)).trans hn) hw).1
  let U := C^(4*m+1)
  have hg : U^7 ≤ root8 n := by
    have hh : U^56 ≤ (n:ℝ) := by
      unfold U
      rw [← Real.log_le_log_iff (by positivity) hn',Real.log_pow,Real.log_pow]
      push_cast
      linarith
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul,← pow_mul,← pow_mul]
    exact hh
  have hh : U ≤ root8 n := ((pow_one U).symm.trans_le
    (pow_le_pow_right₀ b.one (by decide : 1 ≤ 7))).trans hg
  have hr := b.one.trans hh
  refine ⟨b,hg,?_,one_le_pow₀ hr⟩
  unfold tolerance
  calc
    _ ≤ root8 n * root8 n ^ 6 := mul_le_mul_of_nonneg_right (b.types.trans hh) (by positivity)
    _ = root8 n ^ 7 := by ring
    _ ≤ root8 n ^ 8 := pow_le_pow_right₀ hr (by decide)
    _ = _ := root_eight n

def omission (d n : ℕ) := 2*(((d:ℝ)+d*d)*(41*n/tolerance n^2))

theorem omission_zero (d : ℕ) : Tendsto (omission d) atTop (𝓝 0) := by
  have hx : Tendsto (fun n => root8 n^4) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [root_top.eventually (eventually_ge_atTop b),
      root_top.eventually (eventually_ge_atTop 1)] with n hn ho
    exact hn.trans ((pow_one _).symm.trans_le (pow_le_pow_right₀ ho (by decide : 1 ≤ 4)))
  have ht : Tendsto (fun n => 41/root8 n^4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hx
  refine Tendsto.congr' ?_ (show Tendsto (fun n => 2*(((d:ℝ)+d*d)*(41/root8 n^4))) atTop (𝓝 0)
    from by simpa using (ht.const_mul ((d:ℝ)+d*d)).const_mul 2)
  filter_upwards [root_top.eventually (eventually_gt_atTop 0)] with n hn
  change _ = 2*(((d:ℝ)+d*d)*(41*n/(root8 n^6)^2))
  rw [← root_eight n]
  field_simp
  <;> ring

end Virial.RandomMatching.Inverse.Noise
