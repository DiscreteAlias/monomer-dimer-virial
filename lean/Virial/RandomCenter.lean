import Virial.RandomApartLimit
import Virial.RandomPointTotal
import Virial.RandomPointLog

/-!
# Centering by the logarithm of the deterministic mean

Point a union at one of its edges and remove the containing circuit.
For the expectation the disjoint remainder factors in the limit.
Consequently the limiting circuit means are the coefficients of the
logarithm of the mean series. No distributional convergence is required.
-/
noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching

variable {n r : ℕ}

def center (r : ℕ) : ℕ → ℝ := logAt (PowerSeries.mk (occSeries r))

theorem center_zero (r : ℕ) : center r 0 = 0 := by simp [center,logAt]

theorem mean_pointed_error (hr : 3 ≤ r) (k : ℕ) :
    Tendsto (fun n => k * occMean n r k - ∑ i ∈ range k,
      ((i:ℝ)+1) * cutMean n r (i+1) (k-(i+1))) atTop (𝓝 0) := by
  let f (i n : ℕ) (p : Pairing n r) := ((i:ℝ)+1) *
    apart (circuits p (i+1)) (eligiblePairs p (k-(i+1)))
  have hb (i) : Bdd (f i) :=
    (bdd_const _).mul (bdd_apart (a := i+1) (b := k-(i+1)) hr
      (fun _ p => circuits p (i+1)) (fun _ p => eligiblePairs p (k-(i+1)))
      (fun _ p => circuits_sub p (i+1)) (fun _ _ => Subset.rfl))
  have he := tiny_of_clean hr k
    (((bdd_const (k:ℝ)).mul (bdd_eligiblePairs hr k)).sub (bdd_sum (range k) f (fun i _ => hb i)))
    (fun n p h => sub_eq_zero.mpr (pointed_total h))
  have hs (n : ℕ) := pairAvg_sum (range k) (fun i => f i n)
  have ha (i n : ℕ) : pairAvg (f i n) = ((i:ℝ)+1)*cutMean n r (i+1) (k-(i+1)) :=
    pairAvg_mul _ _
  simpa only [pairAvg_sub, pairAvg_mul, hs, ha,occMean] using he.avg

theorem mean_pointed_limit (hr : 3 ≤ r) (k : ℕ) :
    Tendsto (fun n => ∑ i ∈ range k, ((i:ℝ)+1) *
      (cMean n r (i+1) * occMean n r (k-(i+1)))) atTop (𝓝 (k * occSeries r k)) := by
  have he : Tendsto (fun n => ∑ i ∈ range k, ((i:ℝ)+1) *
      (cutMean n r (i+1) (k-(i+1)) - occMean n r (k-(i+1)) * cMean n r (i+1)))
      atTop (𝓝 0) := by
    have hv := tendsto_finset_sum (range k)
      (fun i _ => (cut_error hr (i+1) (k-(i+1))).const_mul ((i:ℝ)+1))
    simpa only [mul_zero,sum_const_zero] using hv
  have h : Tendsto (fun n => occMean n r k) atTop (𝓝 (occSeries r k)) := occSeries_limit hr k
  have ht := ((h.const_mul (k:ℝ)).sub (mean_pointed_error hr k)).sub he
  rw [sub_zero,sub_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [sub_sub_cancel, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem occMean_zero (n r : ℕ) : occMean n r 0 = 1 := by
  simp only [occMean, eligiblePairs_zero,pairAvg_const]

theorem cMean_limit (hr : 3 ≤ r) (d : ℕ) :
    Tendsto (fun n => cMean n r d) atTop (𝓝 (center r d)) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero =>
      simp only [center_zero,cMean,circuits_zero,pairAvg_const]
      exact tendsto_const_nhds
    | succ d =>
      let x := fun (n i : ℕ) => ((i:ℝ)+1) * (cMean n r (i+1) * occMean n r (d+1-(i+1)))
      let y := fun (i : ℕ) => ((i:ℝ)+1) * (center r (i+1) * occSeries r (d+1-(i+1)))
      have hp : Tendsto (fun n => ∑ i ∈ range d, x n i) atTop (𝓝 (∑ i ∈ range d, y i)) := by
        refine tendsto_finset_sum _ fun i hi => ?_
        have := mem_range.mp hi
        exact ((ih (i+1) (by omega)).mul (occSeries_limit hr (d+1-(i+1)))).const_mul _
      have hs : Tendsto (fun n => ∑ i ∈ range (d+1), x n i)
          atTop (𝓝 (∑ i ∈ range (d+1), y i)) := by
        have hm := mean_pointed_limit hr (d+1)
        rw [logAt_pointed (occSeries_zero hr)] at hm
        exact hm
      have ht := (hs.sub hp).div_const ((d:ℝ)+1)
      have hd : (d:ℝ)+1 ≠ 0 := by positivity
      simpa only [sum_range_succ,add_sub_cancel_left,x,y,Nat.sub_self,occMean_zero,
        occSeries_zero hr,mul_one,mul_div_cancel_left₀ _ hd] using ht

theorem center_le (hr : 3 ≤ r) (d : ℕ) :
    center r d ≤ ((r:ℝ)-1)^d := by
  refine le_trans (le_of_tendsto_of_tendsto' (cMean_limit hr d) (occSeries_limit hr d) ?_)
    (occSeries_le hr d)
  exact fun n => pairAvg_mono fun p => circuitCount_le p d

end Virial.RandomMatching
