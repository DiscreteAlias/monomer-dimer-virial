import Virial.RandomCubicRaw
import Virial.RandomCircuitMean

/-!
# Summing the two-coordinate smoothing errors

For active coordinates i and j put M = √λᵢ √λⱼ and q = r−1.
The identity M²ij = q^(i+j) cancels one copy of M against the
smoothing denominator. The remaining M is at most q^m. Thus the
weighted discrepancy sum costs a polynomial in m times q^m/n.
-/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Stein
open Inventory

variable {n r m i : ℕ} {c : ℝ}

def totalRate (n r m : ℕ) : ℝ :=
  ∑ i : Fin (m+1), (2 * |rawParameter r i.val - means (circuitPatterns n r m) i| +
    ∑ j : Fin (m+1), (6 * Real.log (1 + Real.sqrt (rawParameter r i.val) *
      Real.sqrt (rawParameter r j.val)) / (Real.sqrt (rawParameter r i.val) *
      Real.sqrt (rawParameter r j.val))) * meanChange n r i j)

theorem totalRate_nonneg (n r m : ℕ) : 0 ≤ totalRate n r m := by
  refine sum_nonneg fun i _ => add_nonneg (by positivity) (sum_nonneg fun j _ => ?_)
  refine mul_nonneg (div_nonneg (mul_nonneg (by norm_num)
    (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))) (by positivity)) ?_
  unfold meanChange
  refine sum_nonneg fun _ _ => mul_nonneg ?_ (pairAvg_nonneg fun _ => abs_nonneg _)
  unfold pairingFraction
  positivity

namespace FullRate

private theorem active_index (h : Scalar.active i) : (1:ℝ) ≤ i := by
  unfold Scalar.active at h
  exact_mod_cast (show 1 ≤ i by omega)

private theorem parameter_step (r : ℕ) (h : Scalar.active i) :
    rawParameter r i * i = ((r:ℝ)-1)^i := by
  have hi := zero_lt_one.trans_le (active_index h)
  have he : rawParameter r i = ((r:ℝ)-1)^i / i := by
    rcases h with h|h
    · subst i
      simp [rawParameter]
    · have h₂ : i ≠ 2 := by omega
      rw [rawParameter,if_neg h₂,parameter,if_pos h]
  rw [he,div_mul_cancel₀ _ hi.ne']

private theorem log_bound {q M : ℝ} (hq : 1 ≤ q) (hm : 1 ≤ m)
    (h₀ : 0 ≤ M) (h : M ≤ q^m) :
    Real.log (1+M) ≤ (m:ℝ)*Real.log (2*q) := by
  have hp : (1:ℝ) + M ≤ (2*q)^m := by
    rw [mul_pow]
    have h₂ : (2:ℝ) ≤ 2^m := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm
    have h₁ : 1 ≤ q^m := one_le_pow₀ hq
    exact (show (1:ℝ) + M ≤ 2*q^m by linarith).trans
      (mul_le_mul_of_nonneg_right h₂ (zero_le_one.trans h₁))
  have hx := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hx
  exact hx

private theorem kernel_bound {q M a b R X : ℝ} (hq : 1 ≤ q) (hm : 1 ≤ m)
    (hR : 0 ≤ R) (hM : 0 < M) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ha' : a ≤ m) (hb' : b ≤ m) (hs : M^2*a*b ≤ q^(2*m))
    (hx : X ≤ R * (M^2*a*b)) :
    6 * Real.log (1+M) / M * X ≤ 6 * Real.log (2*q) * (m:ℝ)^3 * R * q^m := by
  have hq₀ := zero_lt_one.trans_le hq
  have ha₀ := zero_lt_one.trans_le ha
  have hb₀ := zero_lt_one.trans_le hb
  have hM' : M ≤ q^m := by
    have hh : M^2 ≤ (q^m)^2 := by
      rw [← pow_mul,Nat.mul_comm m 2]
      exact (le_mul_of_one_le_right (sq_nonneg M) ha).trans
        ((le_mul_of_one_le_right (by positivity) hb).trans hs)
    exact le_of_sq_le_sq hh (by positivity)
  have hl := log_bound hq hm hM.le hM'
  have hl₀ := Real.log_nonneg (show 1 ≤ 1+M by linarith)
  have hl' := Real.log_nonneg (show 1 ≤ 2*q by linarith)
  refine (mul_le_mul_of_nonneg_left hx (show 0 ≤ 6*Real.log (1+M)/M by positivity)).trans ?_
  calc
    _ = 6 * Real.log (1+M) * R * M * a * b := by field_simp <;> ring
    _ ≤ 6 * ((m:ℝ)*Real.log (2*q)) * R * q^m * (m:ℝ) * (m:ℝ) := by gcongr
    _ = _ := by ring

theorem weighted_change (hr : 3 ≤ r) (hm : 1 ≤ m) (hn : 0 < n) (hM : 2*m ≤ n)
    (hz : ((2*m:ℕ):ℝ)^2/n ≤ 1/2) (hu : Overlap.scaledLoss n r (2*m) ≤ 1/2)
    (i j : Fin (m+1)) :
    6 * Real.log (1 + Real.sqrt (rawParameter r i.val) * Real.sqrt (rawParameter r j.val)) /
      (Real.sqrt (rawParameter r i.val) * Real.sqrt (rawParameter r j.val)) *
        meanChange n r i j ≤
      6 * Real.log (2*((r:ℝ)-1)) * (m:ℝ)^3 * forceRate n r (2*m) * ((r:ℝ)-1)^m := by
  let q := (r:ℝ)-1
  let M := Real.sqrt (rawParameter r i.val) * Real.sqrt (rawParameter r j.val)
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hq : 1 ≤ (r:ℝ)-1 := by linarith
  have hq₀ := zero_lt_one.trans_le hq
  have hL := Real.log_nonneg (show 1 ≤ 2*((r:ℝ)-1) by linarith)
  have hR := forceRate_nonneg n r (2*m)
  by_cases hi : Scalar.active i.val
  · by_cases hj : Scalar.active j.val
    · have h₁ := zero_lt_one.trans_le (Scalar.active_mean hr hi)
      have h₂ := zero_lt_one.trans_le (Scalar.active_mean hr hj)
      have h₃ : 0 < M := by unfold M; positivity
      have he : M^2 * (i.val:ℝ) * (j.val:ℝ) = q^(i.val+j.val) := by
        rw [pow_add]
        unfold M q
        rw [mul_pow,Real.sq_sqrt h₁.le,Real.sq_sqrt h₂.le,
          ← parameter_step r hi,← parameter_step r hj]
        ring
      refine kernel_bound (M := M) hq hm hR h₃ (active_index hi) (active_index hj)
        (Nat.cast_le.mpr (by omega)) (Nat.cast_le.mpr (by omega)) ?_ ?_
      · rw [he]
        exact pow_le_pow_right₀ hq (by omega)
      · rw [he]
        exact meanChange_rate hr hn hM hz hu i j
    · rw [Scalar.inactive_mean r hj,Real.sqrt_zero,mul_zero,div_zero,zero_mul]
      positivity
  · rw [Scalar.inactive_mean r hi,Real.sqrt_zero,zero_mul,div_zero,zero_mul]
    positivity

private theorem sum_cost {q L R : ℝ} (hq : 0 ≤ q) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hm : (1:ℝ) ≤ m) :
    ((m:ℝ)+1) * (2 * (R*q^m) + ((m:ℝ)+1) * (6 * L * (m:ℝ)^3 * R * q^m)) ≤
      (4+24*L) * (m:ℝ)^5 * R * q^m := by
  have h₁ : (m:ℝ)+1 ≤ 2*(m:ℝ) := by linarith
  have h₂ : 1 ≤ (m:ℝ)^4 := one_le_pow₀ hm
  calc
    _ ≤ 2*(m:ℝ) * (2*(R*q^m)*(m:ℝ)^4 + 2*(m:ℝ) * (6*L*(m:ℝ)^3*R*q^m)) :=
      mul_le_mul h₁ (add_le_add (le_mul_of_one_le_right (by positivity) h₂)
        (mul_le_mul_of_nonneg_right h₁ (by positivity))) (by positivity) (by positivity)
    _ = _ := by ring

end FullRate

theorem totalRate_bound (hr : 3 ≤ r) (hm : 1 ≤ m) (hn : 0 < n) (hM : 2*m ≤ n)
    (hz : ((2*m:ℕ):ℝ)^2/n ≤ 1/2) (hu : Overlap.scaledLoss n r (2*m) ≤ 1/2) :
    totalRate n r m ≤
      ((4+24*Real.log (2*((r:ℝ)-1))) * 16200000 * (r:ℝ)^2) *
      ((m:ℝ)^9 * ((r:ℝ)-1)^m / n) := by
  let q := (r:ℝ)-1
  let L := Real.log (2*q)
  let R := forceRate n r (2*m)
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hq : 1 ≤ q := by unfold q; linarith
  have hq₀ := zero_lt_one.trans_le hq
  have hL : 0 ≤ L := Real.log_nonneg (show 1 ≤ 2*q by linarith)
  have hR : 0 ≤ R := forceRate_nonneg _ _ _
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hz' : (m:ℝ)^2/n ≤ 1/2 :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.mpr (by omega : m ≤ 2*m)) 2) (by positivity)).trans hz
  have hmean (i : Fin (m+1)) :
      |rawParameter r i.val - means (circuitPatterns n r m) i| ≤ R*q^m :=
    (means_error hr hn (by omega) hz' i).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by omega)) hR)
  have hforce : R ≤ 200000*(r:ℝ)^2 * (3*(m:ℝ))^4 / n := by
    unfold R forceRate
    push_cast
    gcongr
    linarith
  calc
    _ ≤ ∑ _i : Fin (m+1), (2*(R*q^m) +
          ∑ _j : Fin (m+1), 6*L*(m:ℝ)^3*R*q^m) := by
      refine sum_le_sum fun i _ => add_le_add
        (mul_le_mul_of_nonneg_left (hmean i) (by norm_num)) ?_
      exact sum_le_sum fun j _ => FullRate.weighted_change hr hm hn hM hz hu i j
    _ ≤ (4+24*L) * (m:ℝ)^5 * R * q^m := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add_one]
      exact FullRate.sum_cost hq₀.le hL hR hm'
    _ ≤ (4+24*L) * (m:ℝ)^5 * (200000*(r:ℝ)^2 * (3*(m:ℝ))^4 / n) * q^m := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hforce
        (by positivity)) (by positivity)
    _ = _ := by unfold L q; ring

theorem totalRate_tendsto (hr : 3 ≤ r) (hc : 0 < c)
    (hu : c < 1 / Real.log ((r:ℝ)-1)) :
    Tendsto (fun n => totalRate n r (logCut c n)) atTop (𝓝 0) := by
  have hq : 1 < (r:ℝ)-1 := by
    have hh : (3:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have ht := (logCut_geometric hc hq hu 9).const_mul
    ((4+24*Real.log (2*((r:ℝ)-1))) * 16200000 * (r:ℝ)^2)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => totalRate_nonneg _ _ _) ?_
  filter_upwards [force_cutoff_eventually r hc] with n h
  exact totalRate_bound hr h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

end Virial.RandomMatching.Stein
