import Virial.RandomSinglePerturbation

/-! Translate relative precision in bits into powers of k/n. -/
noncomputable section
namespace Virial.RandomMatching.Inverse

/-- Written using natural logarithms to avoid a base-change convention. -/
def precisionRatio (n k B : ℕ) : ℝ :=
  B * Real.log 2 / Real.log ((n:ℝ)/k)

theorem bits_lower {n k : ℕ} (hk : 0 < k) (hn : k < n) (B T : ℕ) :
    ((k:ℝ)/n)^T ≤ 1 / (2:ℝ)^B ↔ precisionRatio n k B ≤ T := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hn' : (k:ℝ) < n := by exact_mod_cast hn
  have hp := hk'.trans hn'
  have h := Real.log_pos ((one_lt_div hk').mpr hn')
  unfold precisionRatio
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by positivity : (2:ℝ)^B ≠ 0),
    Real.log_one, Real.log_pow, div_le_iff₀ h]
  <;> simp only [Real.log_div hp.ne' hk'.ne', Real.log_div hk'.ne' hp.ne']
  <;> constructor <;> intro hu <;> linarith

theorem bits_upper {n k : ℕ} (hk : 0 < k) (hn : k < n) (B T : ℕ) :
    1 / (2:ℝ)^B ≤ ((k:ℝ)/n)^T ↔ (T:ℝ) ≤ precisionRatio n k B := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hn' : (k:ℝ) < n := by exact_mod_cast hn
  have hp := hk'.trans hn'
  have h := Real.log_pos ((one_lt_div hk').mpr hn')
  unfold precisionRatio
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by positivity : (2:ℝ)^B ≠ 0),
    Real.log_one, Real.log_pow, Real.log_pow, le_div_iff₀ h]
  <;> simp only [Real.log_div hp.ne' hk'.ne', Real.log_div hk'.ne' hp.ne']
  <;> constructor <;> intro hu <;> linarith

theorem bit_cap {n k : ℕ} (hk : 0 < k) (hn : k < n) (B : ℕ) :
    1 / (2:ℝ)^B ≤ ((k:ℝ)/n)^⌊precisionRatio n k B⌋₊ := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hn' : (k:ℝ) < n := by exact_mod_cast hn
  have h := Real.log_pos ((one_lt_div hk').mpr hn')
  apply (bits_upper hk hn _ _).mpr
  exact Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos (by norm_num)).le) h.le)

end Virial.RandomMatching.Inverse
