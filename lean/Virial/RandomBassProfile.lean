import Virial.RandomBassModes

/-! Derive the Poisson rates, exact weighted trace relation and asymptotic
comparison from a nonnegative even-trace sequence. -/
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse.Bass
open Estimation

variable {V : Type} {q a : ℝ}
structure Traces (M : Modes V q) where
  walks : ℕ → ℝ
  nonneg : ∀ m, 0 ≤ walks m
  formula : ∀ m, (walks m:ℂ) = 2 * ((q:ℂ)^2)^m + M.moment m

namespace Traces
variable {M : Modes V q} (T : Traces M)

def rates (ha : 0 ≤ a) (hu : a ≤ 1) : Means where
  rate n := if n = 0 then 0 else
    (1 - (a^2)^(n+1)) * Spectrum.baseline q n +
      (a^2)^(n+1) * (T.walks (n+1) / (4 * ((n:ℝ)+1)))
  nonneg n := by
    split
    · exact le_rfl
    · have h₁ := pow_le_one₀ (sq_nonneg a) (pow_le_one₀ ha hu) (n := n+1)
      have h₂ := T.nonneg (n+1)
      have h₃ := sub_nonneg.mpr h₁
      unfold Spectrum.baseline
      positivity

theorem rates_trace (ha : 0 ≤ a) (hu : a ≤ 1) (n : ℕ) (hn : n ≠ 0) :
    (((T.rates ha hu).rate n - Spectrum.baseline q n:ℝ):ℂ) * (4*((n:ℂ)+1)) =
    ((a:ℂ)^2)^(n+1) * M.moment (n+1) := by
  simp only [rates, if_neg hn,Spectrum.baseline]
  push_cast
  rw [T.formula]
  have hx : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : n+1 ≠ 0)
  field_simp
  ring

theorem rates_ratio (hq : 1 < q) (ha : 0 ≤ a) (hu : a ≤ 1) (n : ℕ) (hn : n ≠ 0) :
    (((T.rates ha hu).rate n - Spectrum.baseline q n:ℝ):ℂ) * 2 =
    (Spectrum.baseline q n:ℂ) * M.relative a n := by
  have he : M.relative a n =
      ((a:ℂ)^2)^(n+1) * M.moment (n+1) / ((q:ℂ)^2)^(n+1) := by
    rw [Modes.relative, Modes.moment, mul_sum, Finset.sum_div]
    refine sum_congr rfl fun z _ => ?_
    rw [div_pow, mul_pow]
    ring
  rw [he, ← T.rates_trace ha hu n hn]
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast (by linarith : q ≠ 0)
  have hn' : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : n+1 ≠ 0)
  unfold Spectrum.baseline
  push_cast
  field_simp
  <;> ring

theorem comparable (hq : 1 < q) (ha : 0 ≤ a) (hu : a ≤ 1) :
    ∀ᶠ n in atTop, Spectrum.baseline q n / 2 ≤ (T.rates ha hu).rate n ∧
      (T.rates ha hu).rate n ≤ 2 * Spectrum.baseline q n := by
  have ht := (M.relative_zero hq ha hu).norm
  rw [norm_zero] at ht
  filter_upwards [eventually_ge_atTop 1, ht.eventually (gt_mem_nhds zero_lt_one)] with n hn hs
  have hb : 0 ≤ Spectrum.baseline q n := by unfold Spectrum.baseline; positivity
  have he := congrArg norm (T.rates_ratio hq ha hu n (by omega))
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hb, show ‖(2:ℂ)‖ = 2 by norm_num] at he
  have hh := mul_le_of_le_one_right hb (le_of_lt hs)
  constructor <;> linarith [le_abs_self ((T.rates ha hu).rate n - Spectrum.baseline q n),
    neg_le_abs ((T.rates ha hu).rate n - Spectrum.baseline q n)]

def profile (hq : 1 < q) (ha : 0 ≤ a) (hu : a ≤ 1) : Profile q a where
  roots := M.roots
  mult := M.mult
  supported := M.supported
  adj := M.label
  ihara := M.ihara hq
  means := T.rates ha hu
  trace := (eventually_ge_atTop 1).mono (fun n hn => T.rates_trace ha hu n (by omega))
  compare := T.comparable hq ha hu

end Traces
end Virial.RandomMatching.Inverse.Bass
