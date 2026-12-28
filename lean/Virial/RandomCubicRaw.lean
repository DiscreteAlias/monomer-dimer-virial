import Virial.RandomCircuitRate
import Virial.RandomCubicCutoff

/-!
# Scalar comparison on growing prefixes

Each active half-length coordinate gets one square-root saving from
the Poisson Stein solution. With a finite mean comparison, the averaged
forcing estimate yields a uniform event bound through every cutoff
c log n with c log((r−1)^(3/2)) < 1. For degree three this includes
the cutoff used in the graph comparison.
-/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Stein
open Inventory

variable {n r m i : ℕ} {c : ℝ}

def MeanRateBound (n r m : ℕ) : Prop :=
  ∀ i : Fin (m+1), |rawParameter r i.val - means (circuitPatterns n r m) i| ≤
    forceRate n r (2*m) * ((r:ℝ)-1)^i.val

def CubicMeanBound (n m : ℕ) : Prop :=
  ∀ i : Fin (m+1), |rawParameter 3 i.val - means (circuitPatterns n 3 m) i| ≤
    forceRate n 3 (2*m) * (2:ℝ)^i.val

def rawEstimate (n r m : ℕ) : ℝ :=
  (972000000 * (r:ℝ)^2) * ((m:ℝ)^7 * Real.sqrt (((r:ℝ)-1)^3)^m / n)

private theorem active_parameter (r : ℕ) (hi : Scalar.active i) :
    rawParameter r i = ((r:ℝ)-1)^i / i := by
  rcases hi with h|h
  · subst i
    simp [rawParameter]
  · have h₂ : i ≠ 2 := by omega
    rw [rawParameter,if_neg h₂,parameter,if_pos h]

private theorem factor_bound (hr : 3 ≤ r) (hm : 1 ≤ m) (hi : i ≤ m) :
    6 / Real.sqrt (rawParameter r i) * ((r:ℝ)-1)^i ≤
      6 * (m:ℝ) * Real.sqrt ((r:ℝ)-1)^m := by
  let q := (r:ℝ)-1
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hq : 1 ≤ q := by unfold q; linarith
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hq' : 1 ≤ Real.sqrt q := by
    nlinarith [Real.sq_sqrt hq₀.le, Real.sqrt_nonneg q]
  by_cases ha : Scalar.active i
  · have hi₀ : 0 < (i:ℝ) := by
      apply Nat.cast_pos.mpr
      unfold Scalar.active at ha
      omega
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hi' : (i:ℝ) ≤ m := Nat.cast_le.mpr hi
    have hl : Real.sqrt i ≤ (m:ℝ) := (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith⟩
    have hh : (Real.sqrt q ^ i)^2 = q^i := by
      rw [← pow_mul, Nat.mul_comm i 2, pow_mul, Real.sq_sqrt hq₀.le]
    have hs : Real.sqrt (q^i) = Real.sqrt q ^ i :=
      (congrArg Real.sqrt hh.symm).trans (Real.sqrt_sq (by positivity))
    rw [active_parameter r ha]
    change 6 / Real.sqrt (q^i / i) * q^i ≤ 6 * (m:ℝ) * Real.sqrt q ^ m
    rw [Real.sqrt_div (by positivity),hs]
    calc
      _ = 6 * Real.sqrt i * Real.sqrt q ^ i := by
        rw [← hh]
        field_simp
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num))
        (pow_le_pow_right₀ hq' hi) (by positivity) (by positivity)
  · rw [Scalar.inactive_mean r ha,Real.sqrt_zero,div_zero,zero_mul]
    positivity

private theorem averaged_bound (hr : 3 ≤ r) (hn : 0 < n) (hM : 2*m ≤ n)
    (hz : ((2*m:ℕ):ℝ)^2/n ≤ 1/2) (hu : Overlap.scaledLoss n r (2*m) ≤ 1/2)
    (i : Fin (m+1)) :
    Scalar.averaged (circuitPatterns n r m) i ≤
      ((m:ℝ)+1) * (forceRate n r (2*m) * ((r:ℝ)-1)^i.val * ((r:ℝ)-1)^m) := by
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hq : 1 ≤ (r:ℝ)-1 := by linarith
  have hf := forceRate_nonneg n r (2*m)
  have he : Scalar.averaged (circuitPatterns n r m) i =
      ∑ j : Fin (m+1), meanChange n r i j := by
    unfold Scalar.averaged meanChange
    simp_rw [mul_sum]
    rw [sum_comm]
  rw [he]
  calc
    _ ≤ ∑ _j : Fin (m+1), forceRate n r (2*m) * ((r:ℝ)-1)^i.val * ((r:ℝ)-1)^m := by
      refine sum_le_sum fun j _ => (meanChange_rate hr hn hM hz hu i j).trans ?_
      rw [pow_add,mul_assoc (forceRate n r (2*m)) _ (((r:ℝ)-1)^m)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hq (by omega : j.val ≤ m)) (pow_nonneg (by linarith) _)) hf
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add_one]

private theorem contribution (hr : 3 ≤ r) (hm : 1 ≤ m) (hn : 0 < n) (hM : 2*m ≤ n)
    (hz : ((2*m:ℕ):ℝ)^2/n ≤ 1/2) (hu : Overlap.scaledLoss n r (2*m) ≤ 1/2)
    (hmean : MeanRateBound n r m) (i : Fin (m+1)) :
    6 / Real.sqrt (rawParameter r i.val) *
        (|rawParameter r i.val - means (circuitPatterns n r m) i| +
          2 * Scalar.averaged (circuitPatterns n r m) i) ≤
      30 * (m:ℝ)^2 * forceRate n r (2*m) * Real.sqrt (((r:ℝ)-1)^3)^m := by
  let q := (r:ℝ)-1
  let R := forceRate n r (2*m)
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hq : 1 ≤ q := by unfold q; linarith
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hf : 0 ≤ R := forceRate_nonneg _ _ _
  have h₀ : 1 ≤ q^m := one_le_pow₀ hq
  have h₁ : 1 ≤ (m:ℝ)*q^m := one_le_mul_of_one_le_of_one_le hm' h₀
  have h₂ : 1 + 2*((m:ℝ)+1)*q^m ≤ 5*(m:ℝ)*q^m := by
    linarith only [h₁,mul_le_mul_of_nonneg_right (show (m:ℝ)+1 ≤ 2*m by linarith)
      (pow_nonneg hq₀.le m)]
  have hd : |rawParameter r i.val - means (circuitPatterns n r m) i| +
      2 * Scalar.averaged (circuitPatterns n r m) i ≤ q^i.val * (R * (5*(m:ℝ)*q^m)) := by
    refine (add_le_add (hmean i) (mul_le_mul_of_nonneg_left
      (averaged_bound hr hn hM hz hu i) (by norm_num : (0:ℝ) ≤ 2))).trans ?_
    calc
      _ = (R*q^i.val) * (1 + 2*((m:ℝ)+1)*q^m) := by unfold R q; ring
      _ ≤ (R*q^i.val) * (5*(m:ℝ)*q^m) := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = _ := by ring
  have he : Real.sqrt (q^3) = Real.sqrt q * q := by
    rw [show q^3 = q * q^2 by ring,Real.sqrt_mul hq₀.le,Real.sqrt_sq hq₀.le]
  refine (mul_le_mul_of_nonneg_left hd (show 0 ≤ 6 / Real.sqrt (rawParameter r i.val)
    by positivity)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (factor_bound hr hm (by omega : i.val ≤ m))
    (show 0 ≤ R * (5*(m:ℝ)*q^m) by positivity)).trans_eq ?_
  change 6*(m:ℝ)*Real.sqrt q^m * (R*(5*(m:ℝ)*q^m)) = 30*(m:ℝ)^2 * R * Real.sqrt (q^3)^m
  rw [he,mul_pow]
  ring

theorem raw_estimate (hr : 3 ≤ r) (hm : 1 ≤ m) (hn : 0 < n) (hM : 2*m ≤ n)
    (hz : ((2*m:ℕ):ℝ)^2/n ≤ 1/2) (hu : Overlap.scaledLoss n r (2*m) ≤ 1/2)
    (hmean : MeanRateBound n r m) : RawBound n r m (rawEstimate n r m) := by
  intro P
  refine (Scalar.rawBound_of_averaged hr (circuitPatterns n r m)
    (circuitPatterns_counts m) P).trans ?_
  refine (sum_le_sum (s := univ) (fun i _ => contribution hr hm hn hM hz hu hmean i)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add_one]
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hf := forceRate_nonneg n r (2*m)
  have hf' : forceRate n r (2*m) ≤ 200000*(r:ℝ)^2 * (3*(m:ℝ))^4 / n := by
    unfold forceRate
    push_cast
    gcongr
    linarith
  calc
    _ ≤ 2*(m:ℝ) * (30 * (m:ℝ)^2 * (200000*(r:ℝ)^2 * (3*(m:ℝ))^4 / n) *
        Real.sqrt (((r:ℝ)-1)^3)^m) := by
      exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hf' (by positivity)) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by unfold rawEstimate; ring

theorem force_cutoff_eventually (r : ℕ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ logCut c n ∧ 0 < n ∧ 2*logCut c n ≤ n ∧
      ((2*logCut c n:ℕ):ℝ)^2/n ≤ 1/2 ∧ Overlap.scaledLoss n r (2*logCut c n) ≤ 1/2 := by
  have h₂ : Tendsto (fun n : ℕ => ((2*logCut c n:ℕ):ℝ)^2/n) atTop (𝓝 0) := by
    convert (logCut_pow_div hc 2).const_mul 4 using 1
    · funext n
      push_cast
      ring
    · norm_num
  have h₃ : Tendsto (fun n : ℕ => Overlap.scaledLoss n r (2*logCut c n)) atTop (𝓝 0) := by
    convert (logCut_pow_div hc 3).const_mul (131072 * (r:ℝ)^2) using 1
    · funext n
      unfold Overlap.scaledLoss Excess.loss
      push_cast
      ring
    · simp only [mul_zero]
  filter_upwards [(logCut_grows hc).eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (0:ℕ),(logCut_pow_div hc 1).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),h₂.eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),h₃.eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hm hn h₁ hz hu
  refine ⟨hm,hn,?_,hz.le,hu.le⟩
  rw [pow_one,div_lt_iff₀ (by positivity : (0:ℝ) < n)] at h₁
  have h : (2:ℝ)*logCut c n ≤ n := by linarith
  exact_mod_cast h

theorem growing_raw_of_means (hr : 3 ≤ r) (hc : 0 < c)
    (hu : c < 1 / Real.log (Real.sqrt (((r:ℝ)-1)^3)))
    (h : ∀ᶠ n in atTop, MeanRateBound n r (logCut c n)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, RawBound n r (logCut c n) (ε n) := by
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hs : 1 < Real.sqrt (((r:ℝ)-1)^3) := by
    apply Real.lt_sqrt_of_sq_lt
    have hq : 2 ≤ (r:ℝ)-1 := by linarith
    exact lt_of_lt_of_le (by norm_num : (1:ℝ)^2 < 2^3)
      (pow_le_pow_left₀ (by norm_num) hq _)
  refine ⟨fun n => rawEstimate n r (logCut c n),?_,?_⟩
  · simpa only [rawEstimate,mul_zero] using
      (logCut_geometric hc hs hu 7).const_mul (972000000 * (r:ℝ)^2)
  · filter_upwards [force_cutoff_eventually r hc,h] with n he hmean
    exact raw_estimate hr he.1 he.2.1 he.2.2.1 he.2.2.2.1 he.2.2.2.2 hmean

theorem cubic_raw_of_means (h : ∀ᶠ n in atTop, CubicMeanBound n (cubicCut n)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, RawBound n 3 (cubicCut n) (ε n) := by
  have he : ((3:ℕ):ℝ)-1 = 2 := by norm_num
  apply growing_raw_of_means (by decide : 3 ≤ 3) cubicSlope_pos
  · rw [he]
    exact cubicSlope_sqrt
  · filter_upwards [h] with n hn
    simpa only [CubicMeanBound,MeanRateBound,he,cubicCut] using hn

end Virial.RandomMatching.Stein
