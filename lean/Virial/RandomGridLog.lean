import Virial.RandomGridPower
import Virial.RandomGridTaylor

/-!
# Transfer of the real logarithm to the coefficientwise formal logarithm

The comparison needs only bounded moments of each fixed normalized
Newton coefficient of the matching ratios.
-/

noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching

variable {r : ℕ}

namespace Grid

private theorem diff_linear_sum (m j x : ℕ) (c : ℕ → ℝ) (f : ℕ → ℕ → ℝ) :
    diff j (fun i => ∑ a ∈ range m, c a * f a i) x =
      ∑ a ∈ range m, c a * diff j (f a) x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => simp only [diff, ih, sum_sub_distrib, mul_sub]

theorem coeff_logTaylor (f : ℕ → ℝ) (n j : ℕ) :
    coeff n (fun i => logTaylor j (f i)) j =
      ∑ a ∈ range j, ((-1 : ℝ)^a / (a+1)) * coeff n (fun i => (f i - 1)^(a+1)) j := by
  unfold logTaylor coeff
  rw [diff_linear_sum j j 0 (fun a => (-1 : ℝ)^a / (a+1))
    (fun a i => (f i - 1)^(a+1)), mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Represents.log {f : Values r} {F : SeriesFamily r} (hf : Represents f F) (j : ℕ) :
    Close (fun n p => coeff n (fun i => logTaylor j (f n p i)) j)
      (fun n p => logAt (F n p) j) := by
  have hg := hf.sub represents_one
  simp only [coeff_logTaylor, logAt]
  exact close_sum (range j)
    (fun a n p => ((-1 : ℝ)^a / (a+1)) * coeff n (fun i => (f n p i - 1)^(a+1)) j)
    (fun a n p => ((-1 : ℝ)^a / (a+1)) * PowerSeries.coeff j ((F n p - 1)^(a+1)))
    (fun a _ => (close_const _).mul (hg.pow (a+1) j))

end Grid

/-- Each real logarithmic coefficient is approximated in absolute mean
by the same coefficient of the formal logarithm of the Newton series. -/
theorem tiny_pairLog_logAt (hr : 0 < r)
    (h : ∀ j, Bdd (fun n (p : Pairing n r) => coeff n (pairRatio p) j)) (j : ℕ) :
    Tiny (fun n (p : Pairing n r) => coeff n (pairLog p) j -
      logAt (PowerSeries.mk (coeff n (pairRatio p))) j) := by
  have hp := Grid.represents_mk (r := r) (fun _ p => pairRatio p) h
  have ht := (tiny_pairLog_taylor hr j).add (hp.log j).tiny
  exact ht.congr (Eventually.of_forall fun n p => by ring)

end Virial.RandomMatching
