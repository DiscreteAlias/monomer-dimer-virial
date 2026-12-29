import Virial.RandomBicycleRate
import Virial.RandomBicycleMoment
import Virial.RandomNoiseTail

/-!
# Probability consequences in the noisy degree-nine experiment

The centring mean below is always taken before conditioning. The
simplicity probability is controlled by the length-two coordinate
of the existing noisy lift theorem, without a union bound.
-/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Bicycle
open Inverse Inverse.Estimation Inverse.Lift Inverse.Noise Inverse.Bass

variable {n : ℕ} {F : Base 9} {a : ℝ}

def sheets (N : ℕ) := 24*N

theorem sheets_grow : Tendsto sheets atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop k] with N h
  unfold sheets
  omega

def rawNine (F : Base 9) (ha : 0 ≤ a) (N : ℕ) :=
  before (canonical F (by decide) (sheets N)) ha

theorem simplicity_limit (hF : F.order = 48) (ha : 0 < a) (hu : a ≤ 1) :
    Tendsto (fun N => eventMass (rawNine F ha.le N) (simples (sheets N) 9)) atTop
      (𝓝 (Real.exp (-pairRate 9 a))) := by
  let l := Filter.map sheets atTop
  have hl : l ≤ atTop := sheets_grow
  have hf : ∀ᶠ n in l, admissible F n := by
    change ∀ᶠ N in atTop, admissible F (sheets N)
    exact Eventually.of_forall fun N => ⟨N,by rw [hF,sheets]; omega⟩
  have hd : 3 ≤ 9 := by decide
  obtain ⟨c,hc,δ,hδ,hw⟩ := forward_pos hd hl ha hu hf
  have hg : Tendsto (fun n : ℕ => Real.log n) l atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).mono_left hl
  have hm : ∀ᶠ (n : ℕ) in l, 2*((1:ℕ):ℝ) ≤ c * Real.log n := by
    filter_upwards [hg.eventually (eventually_ge_atTop (2/c))] with n hn
    rw [Nat.cast_one,mul_one,mul_comm]
    exact (div_le_iff₀ hc).mp hn
  have h : Tendsto (fun n => eventMass (before (canonical F hd n) ha.le) (simples n 9)) l
      (𝓝 (Real.exp (-pairRate 9 a))) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hw,hm,hδ.eventually (gt_mem_nhds hε)] with n hw' hm' hn
    rw [Real.dist_eq]
    refine lt_of_le_of_lt ?_ (show δ n < ε from hn)
    exact survival (μ := (F.profile hd ha.le hu).means) (by decide : 0 < 1)
      rfl (rate_nonneg 9 ha.le hu) (hw' 1 (by decide) hm')
  exact h.comp (show Tendsto sheets atTop l from le_rfl)

theorem pair_rate_value : pairRate 9 (49/50) = 792/625 := by norm_num [pairRate]

def largeDeviation (P : Law (Pairing n 9)) (t : ℕ) (z : ℝ) :=
  {p : Pairing n 9 | z ≤ |statistic t p - expectation P (statistic t)|}

theorem chebyshev (P : Law (Pairing n 9)) (t : ℕ) {z : ℝ} (hz : 0 < z) :
    eventMass P (largeDeviation P t z) ≤ variance P t / z^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hz),eventMass,tsum_fintype,sum_mul]
  refine sum_le_sum fun p _ => ?_
  by_cases h : p ∈ largeDeviation P t z
  · rw [Set.indicator_of_mem h]
    apply mul_le_mul_of_nonneg_left _ (P.nonneg _)
    have hx : z ≤ |statistic t p - expectation P (statistic t)| := h
    exact (pow_le_pow_left₀ hz.le hx 2).trans_eq (sq_abs _)
  · rw [Set.indicator_of_notMem h,zero_mul]
    exact mul_nonneg (P.nonneg _) (sq_nonneg _)

theorem conditional_transfer {size : ℕ → ℕ} (P : ∀ N, Law (Pairing (size N) 9))
    (E : ∀ N, Set (Pairing (size N) 9)) {b : ℝ} (hb : 0 < b)
    (hs : Tendsto (fun N => eventMass (P N) (simples (size N) 9)) atTop (𝓝 b))
    (he : Tendsto (fun N => eventMass (P N) (E N)) atTop (𝓝 0)) :
    Tendsto (fun N => eventMass (simpleLaw (P N)) (E N)) atTop (𝓝 0) := by
  have h := he.div hs hb.ne'
  rw [zero_div] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => event_nonneg _ _) ?_ h
  filter_upwards [hs.eventually (lt_mem_nhds hb)] with N hn
  have hp : 0 < eventMass (P N) (simples (size N) 9) := hn
  rw [simpleLaw,dif_pos hp]
  exact condition_le _ _ hp _

end Virial.RandomMatching.Bicycle
