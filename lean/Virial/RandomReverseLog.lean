import Virial.RandomDeconvolution
import Virial.RandomSeriesQuotient

/-!
# Stability of the logarithm in a finite coefficient norm

Divide the two exponentials by the reference exponential. A small error
from one permits a logarithm estimate with a constant independent of
the cutoff. Only the reference logarithm enters the bound.
-/

noncomputable section
open Finset
open PowerSeries (constantCoeff)

namespace Virial.RandomMatching

variable {m : ℕ} {A B : ℕ → ℝ} {F : PowerSeries ℝ}

private lemma reverse_geom {x : ℝ} (hx : 0 ≤ x) (hs : x ≤ 1/2) (s : ℕ) :
    (∑ i ∈ range s, x^(i+1)) ≤ 2*x := by
  induction s with
  | zero => rw [sum_range_zero]; positivity
  | succ s ih =>
    have h : (∑ i ∈ range s, x^(i+1+1)) = (∑ i ∈ range s, x^(i+1)) * x := by
      rw [sum_mul]
      exact sum_congr rfl fun i _ => pow_succ x (i+1)
    rw [sum_range_succ', h, pow_one]
    linarith only [mul_le_mul_of_nonneg_right ih hx,
      mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*x)]

/-- The finite Taylor polynomial through m determines every log coefficient through m. -/
theorem truncMass_logAt_small (hF : constantCoeff F = 1)
    (hs : truncMass m (psVector (F-1)) ≤ 1/2) :
    truncMass m (logAt F) ≤ 2 * truncMass m (psVector (F-1)) := by
  let Q := psVector (F-1)
  let U := fun i j : ℕ => ((-1 : ℝ)^i / ((i : ℝ)+1)) * seriesPow Q (i+1) j
  have hQ : PowerSeries.mk Q = F-1 := by
    apply PowerSeries.ext
    intro j
    simp [Q, psVector]
  have he : truncMass m (logAt F) = truncMass m (fun j => ∑ i ∈ range m, U i j) := by
    unfold truncMass
    refine sum_congr rfl fun j hj => ?_
    rw [logAt_part hF (mem_range_succ_iff.mp hj)]
    simp only [logPart, map_sum, PowerSeries.coeff_C_mul, U, seriesPow, hQ]
  rw [he]
  refine (truncMass_sum (range m) m U).trans ?_
  refine le_trans ?_ (reverse_geom (truncMass_nonneg m Q) hs m)
  refine sum_le_sum fun i _ => ?_
  have hcoef : |(-1 : ℝ)^i / ((i : ℝ)+1)| ≤ 1 := by
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (i : ℝ)+1)]
    exact div_le_self zero_le_one (le_add_of_nonneg_left (by positivity))
  change truncMass m (fun j => ((-1 : ℝ)^i / ((i : ℝ)+1)) * seriesPow Q (i+1) j) ≤
    truncMass m Q ^ (i+1)
  rw [truncMass_scale]
  exact (mul_le_of_le_one_left (truncMass_nonneg _ _) hcoef).trans (seriesPow_bound m Q _)

/-- The formal logarithm of the exponential quotient, coefficient by coefficient. -/
theorem logAt_seriesExp_sub (ha : A 0 = 0) (hb : B 0 = 0) :
    logAt (PowerSeries.mk (seriesExp A) * PowerSeries.mk (seriesExp (fun j => -B j))) =
      (fun j => A j - B j) := by
  have hn : (fun j => -B j) 0 = 0 := by simp [hb]
  have h := logAt_mul (seriesExp_constantCoeff A) (seriesExp_constantCoeff (fun j => -B j))
  rw [logAt_seriesExp ha, logAt_seriesExp (A := fun j => -B j) hn] at h
  funext j
  simpa only [map_add, PowerSeries.coeff_mk, sub_eq_add_neg] using
    congrArg (PowerSeries.coeff j) h

theorem seriesExp_mul_neg (hb : B 0 = 0) :
    PowerSeries.mk (seriesExp B) * PowerSeries.mk (seriesExp (fun j => -B j)) = 1 := by
  have hc : constantCoeff
      (PowerSeries.mk (seriesExp B) * PowerSeries.mk (seriesExp (fun j => -B j))) = 1 := by
    rw [map_mul, seriesExp_constantCoeff, seriesExp_constantCoeff, one_mul]
  apply PowerSeries.ext
  intro j
  refine coeff_eq_of_logAt_eq_through hc (show constantCoeff (1 : PowerSeries ℝ) = 1 from map_one _)
    (m := j) ?_ j le_rfl
  intro i _
  rw [logAt_seriesExp_sub hb hb]
  simp [logAt]

/-- Multiplication by the inverse reference exponential costs at most exp of its log norm. -/
theorem truncMass_exp_quotient_sub_one (hb : B 0 = 0) {e : ℝ}
    (he : truncMass m (fun j => seriesExp A j - seriesExp B j) ≤ e) :
    truncMass m (psVector (PowerSeries.mk (seriesExp A) *
      PowerSeries.mk (seriesExp (fun j => -B j)) - 1)) ≤ e * Real.exp (truncMass m B) := by
  have hn : (fun j => -B j) 0 = 0 := by simp [hb]
  have he₀ := (truncMass_nonneg _ _).trans he
  have hi : truncMass m (seriesExp (fun j => -B j)) ≤ Real.exp (truncMass m B) := by
    have hnorm : truncMass m (fun j => -B j) = truncMass m B := by simp [truncMass]
    have h := seriesExp_bound m (A := fun j => -B j) hn
    rwa [hnorm] at h
  have hdiff : psVector (PowerSeries.mk (seriesExp A) - PowerSeries.mk (seriesExp B)) =
      (fun j => seriesExp A j - seriesExp B j) := by
    funext j
    simp [psVector]
  have hneg : psVector (PowerSeries.mk (seriesExp (fun j => -B j))) =
      seriesExp (fun j => -B j) := by
    funext j
    simp [psVector]
  have hquot : PowerSeries.mk (seriesExp A) * PowerSeries.mk (seriesExp (fun j => -B j)) - 1 =
      (PowerSeries.mk (seriesExp A) - PowerSeries.mk (seriesExp B)) *
        PowerSeries.mk (seriesExp (fun j => -B j)) := by
    rw [sub_mul, seriesExp_mul_neg hb]
  rw [hquot, psVector_mul, hdiff, hneg]
  exact (truncMass_conv m _ _).trans (mul_le_mul he hi (truncMass_nonneg _ _) he₀)

theorem reverse_log_stability (ha : A 0 = 0) (hb : B 0 = 0) {e : ℝ}
    (he : truncMass m (fun j => seriesExp A j - seriesExp B j) ≤ e)
    (hs : e * Real.exp (truncMass m B) ≤ 1/2) :
    truncMass m (fun j => A j - B j) ≤ 2 * (e * Real.exp (truncMass m B)) := by
  have hc : constantCoeff
      (PowerSeries.mk (seriesExp A) * PowerSeries.mk (seriesExp (fun j => -B j))) = 1 := by
    rw [map_mul, seriesExp_constantCoeff, seriesExp_constantCoeff, one_mul]
  have hq := truncMass_exp_quotient_sub_one hb he
  have hl := truncMass_logAt_small hc (hq.trans hs)
  rw [logAt_seriesExp_sub ha hb] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left hq (by norm_num))

end Virial.RandomMatching
