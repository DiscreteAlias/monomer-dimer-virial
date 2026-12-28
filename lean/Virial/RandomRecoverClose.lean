import Virial.RandomGridClose

/-!
# Stability under fixed polynomial operations

The two arguments have bounded moments of every fixed order. Their
difference tends to zero in absolute mean.
-/

noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching

variable {r : ℕ}

abbrev RecoverObs (r : ℕ) := ∀ n, Pairing n r → PowerSeries ℝ

def RecoverSeriesClose (f g : RecoverObs r) : Prop :=
  ∀ k, Grid.Close (fun n p => PowerSeries.coeff k (f n p))
    (fun n p => PowerSeries.coeff k (g n p))

variable {f g b c : RecoverObs r}

theorem RecoverSeriesClose.const (a : PowerSeries ℝ) :
    RecoverSeriesClose (r := r) (fun _ _ => a) (fun _ _ => a) :=
  fun k => Grid.close_const (PowerSeries.coeff k a)

theorem RecoverSeriesClose.sub (h : RecoverSeriesClose f g) (h' : RecoverSeriesClose b c) :
    RecoverSeriesClose (fun n p => f n p - b n p) (fun n p => g n p - c n p) := by
  intro k
  simp only [map_sub]
  exact (h k).sub (h' k)

theorem RecoverSeriesClose.mul (h : RecoverSeriesClose f g) (h' : RecoverSeriesClose b c) :
    RecoverSeriesClose (fun n p => f n p * b n p) (fun n p => g n p * c n p) := by
  intro k
  simp only [PowerSeries.coeff_mul]
  refine Grid.close_sum (antidiagonal k)
    (fun i n p => PowerSeries.coeff i.1 (f n p) * PowerSeries.coeff i.2 (b n p))
    (fun i n p => PowerSeries.coeff i.1 (g n p) * PowerSeries.coeff i.2 (c n p)) ?_
  exact fun i _ => (h i.1).mul (h' i.2)

theorem RecoverSeriesClose.pow (h : RecoverSeriesClose f g) (m : ℕ) :
    RecoverSeriesClose (fun n p => f n p ^ m) (fun n p => g n p ^ m) := by
  induction m with
  | zero => simpa only [pow_zero] using (RecoverSeriesClose.const (r := r) 1)
  | succ m ih => simpa only [pow_succ] using ih.mul h

theorem RecoverSeriesClose.logAt (h : RecoverSeriesClose f g) (j : ℕ) :
    Grid.Close (fun n p => logAt (f n p) j) (fun n p => logAt (g n p) j) := by
  unfold Virial.RandomMatching.logAt
  refine Grid.close_sum (range j)
    (fun i n p => ((-1 : ℝ)^i / (i+1)) * PowerSeries.coeff j ((f n p-1)^(i+1)))
    (fun i n p => ((-1 : ℝ)^i / (i+1)) * PowerSeries.coeff j ((g n p-1)^(i+1))) ?_
  intro i _
  exact (Grid.close_const _).mul ((h.sub (RecoverSeriesClose.const 1)).pow (i+1) j)

end Virial.RandomMatching
