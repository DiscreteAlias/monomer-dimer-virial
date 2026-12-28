import Virial.RandomSquare
import Virial.RandomLattice

/-!
# Subcritical weights and the level exponent

On the first n/d levels the saddle variable satisfies q v ≤ √(1/d).
As d tends to infinity, the product of the level base and the column
base tends to S √q / (q+1-S). The condition S θ < 1 puts this limit
strictly below one.
-/

noncomputable section
open Filter Topology
namespace Virial.RandomMatching.SmallLevels

def amplitudeBase (q : ℝ) (d : ℕ) : ℝ := (1 + Real.sqrt (1/(d:ℝ))) / Real.sqrt q

def lowerDegree (q : ℝ) (d : ℕ) : ℝ := q + 1 - 1/(d:ℝ)

def columnBase (q S : ℝ) (d : ℕ) : ℝ :=
  S * (lowerDegree q d - 1) / (lowerDegree q d - S)

structure Window (q S : ℝ) (d : ℕ) : Prop where
  pos : 0 < d
  degree : 2 ≤ q
  weight : 1 ≤ S
  gap : S < lowerDegree q d
  decay : amplitudeBase q d * columnBase q S d < 1

variable {q S : ℝ} {d n j : ℕ}

theorem div_bound (hd : 0 < d) : (1:ℝ)/d ≤ 1 :=
  (div_le_one (by positivity : (0:ℝ) < d)).mpr (by exact_mod_cast hd)

theorem Window.lower (h : Window q S d) : 2 ≤ lowerDegree q d := by
  unfold lowerDegree
  linarith [h.degree, div_bound h.pos]

theorem amplitudeBase_pos (hq : 2 ≤ q) (d : ℕ) : 0 < amplitudeBase q d := by
  have hq₀ : 0 < q := by linarith
  unfold amplitudeBase
  positivity

theorem Window.column_pos (h : Window q S d) : 0 < columnBase q S d :=
  div_pos (mul_pos (zero_lt_one.trans_le h.weight) (by linarith [h.lower]))
    (sub_pos.mpr h.gap)

theorem window_exists (hq : 2 ≤ q) (hs : 1 ≤ S)
    (hu : S * ((1 + Real.sqrt q) / (q+1)) < 1) :
    ∃ d : ℕ, Window q S d := by
  have hq₀ : 0 < q := by linarith
  have hs₀ : 0 < S := by linarith
  have hq' := Real.sqrt_pos.mpr hq₀
  rw [← mul_div_assoc, div_lt_one (by positivity : 0 < q+1)] at hu
  have hden : 0 < q+1-S := by linarith [mul_pos hs₀ hq']
  let f := fun t : ℝ =>
    ((1 + Real.sqrt t) / Real.sqrt q) * (S * (q + 1 - t - 1) / (q + 1 - t - S))
  have hf : ContinuousAt f 0 := by
    unfold f
    fun_prop (disch := first | positivity | linarith)
  have hl : f 0 < 1 := by
    have he : f 0 = S * Real.sqrt q / (q+1-S) := by
      unfold f
      rw [Real.sqrt_zero, add_zero, sub_zero, add_sub_cancel_right]
      rw [div_mul_div_comm, one_mul, div_eq_div_iff (by positivity) hden.ne']
      rw [show S * Real.sqrt q * (Real.sqrt q * (q+1-S)) =
        S * (Real.sqrt q)^2 * (q+1-S) by ring, Real.sq_sqrt hq₀.le]
    rw [he, div_lt_one hden]
    linarith
  have hε : Tendsto (fun d : ℕ => 1/(d:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have ha := (hf.tendsto.comp hε).eventually (gt_mem_nhds hl)
  have hb := hε.eventually (gt_mem_nhds hden)
  obtain ⟨d,hd,h₁,h₂⟩ := ((eventually_gt_atTop (0:ℕ)).and (ha.and hb)).exists
  refine ⟨d,hd,hq,hs,?_,h₁⟩
  change (1:ℝ)/d < q+1-S at h₂
  unfold lowerDegree
  linarith

theorem saddle_ratio {x : ℝ} (hq : 2 ≤ q) (hd : 0 < d)
    (hx : 0 ≤ x) (hu : x ≤ 1/(d:ℝ)) :
    (1 + q * saddle q x) / (Real.sqrt q * (1 + saddle q x)) ≤ amplitudeBase q d := by
  have hq₀ : 0 < q := by linarith
  have hx₁ := hu.trans (div_bound hd)
  have hp : 0 < q * (q+1-x) := mul_pos hq₀ (by linarith)
  let v := saddle q x
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hsq : (q*v)^2 ≤ 1/(d:ℝ) := by
    calc
      _ = q * q * v^2 := by ring
      _ ≤ q * (q+1-x) * v^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hq₀.le)
          (sq_nonneg v)
      _ = x := by
        unfold v saddle
        rw [Real.sq_sqrt (div_nonneg hx hp.le), mul_div_cancel₀ _ hp.ne']
      _ ≤ _ := hu
  have h := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (mul_nonneg hq₀.le hv)] at h
  change (1 + q*v) / (Real.sqrt q * (1+v)) ≤ (1 + Real.sqrt (1/(d:ℝ))) / Real.sqrt q
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact mul_le_mul (by linarith) (le_mul_of_one_le_right (by positivity) (by linarith))
    (by positivity) (by positivity)

theorem exp_phi_bound (hq : 2 ≤ q) (hd : 0 < d) (hn : 0 < n) (hj : j ≤ n / d) :
    Real.exp ((n:ℝ) * Phi q ((j:ℝ)/n)) ≤ amplitudeBase q d ^ j := by
  have hn₀ : 0 < (n:ℝ) := by positivity
  have hu : (j:ℝ) / n ≤ 1/(d:ℝ) := by
    rw [div_le_div_iff₀ hn₀ (by positivity : (0:ℝ) < d), one_mul]
    exact_mod_cast (Nat.le_div_iff_mul_le hd).mp hj
  have h := mul_le_mul_of_nonneg_left
    (phi_le_of_ratio hq (by positivity) (hu.trans (div_bound hd))
      (saddle_ratio hq hd (by positivity) hu)) hn₀.le
  rw [← mul_assoc, mul_div_cancel₀ _ hn₀.ne'] at h
  apply (Real.exp_le_exp.mpr h).trans
  rw [Real.exp_nat_mul, Real.exp_log (amplitudeBase_pos hq d)]

end Virial.RandomMatching.SmallLevels
