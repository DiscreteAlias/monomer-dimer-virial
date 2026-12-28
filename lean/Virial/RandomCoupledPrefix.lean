import Virial.RandomPullMass
import Virial.RandomGridStability
import Virial.RandomSeriesQuotient

/-! Deterministic comparison on successful cycle couplings. The right hand side
only uses the target norm, the column error and the collision scale. -/

noncomputable section
open Finset
namespace Virial.RandomMatching

variable {n r m : ℕ} {p : Pairing n r} {c : ℕ → ℝ}

theorem clean_expansion (hr : 3 ≤ r) (hm : m ≤ n) (hc : Clean p m)
    (ha : ∀ k, k ≤ m → c k = circuitCount p k) (j : ℕ) (hj : j ≤ m) :
    (∑ s ∈ range (j+1), coeff n (pairRatio p) s * composedColumn n r s (j-s)) =
      truncConv (seriesExp (cycleTarget r c)) (psVector (composedMean r)) j := by
  rw [← composed_triangle hr p (hj.trans hm)]
  exact coeff_eq_truncConv_seriesExp_of_logAt_sub (composedLoops_const p)
    (composedMean_const hr) (fun _ hk => clean_composed_log hr hc ha hk) j hj

def transportCost (n m : ℕ) (ε M : ℝ) : ℝ :=
  (4 * ε * Real.exp M + 2 * (m:ℝ)^2 / n * Real.exp (2 * M)) * Real.exp M

def ColumnError (n r m : ℕ) (ε : ℝ) : Prop :=
  ∀ s, s ≤ m → truncMass (m-s)
    (fun j => composedColumn n r s j - psVector (composedMean r) j) ≤ ε

theorem simple_exp_eq (hr : 3 ≤ r) (hp : SimplePair p) {j : ℕ} (hj : j ≤ n) :
    coeff n (fun i => Real.exp (logError r (pairGraph p) i)) j = coeff n (pairRatio p) j := by
  rw [coeff,coeff]
  congr 1
  apply diff_congr
  intro i _ hi
  have hi' : i ≤ n := by omega
  have h₁ := matchingCount_pos (show 0 < r by omega) (simplePair_iff_regular.mp hp) i hi'
  have h₂ := pairingMean_pos (show 0 < r by omega) hi'
  rw [pairRatio_simple hp, logError, residual, normalized, Real.exp_log (div_pos h₁ h₂)]

theorem coupled_prefix (hr : 3 ≤ r) (hn : 0 < n) (hm : m ≤ n)
    (hp : SimplePair p) (hc : Clean p m) (ha : ∀ k, k ≤ m → c k = circuitCount p k)
    (hD : truncMass m (psVector (composedMean r)⁻¹) ≤ 2)
    {ε : ℝ} (hU : ColumnError n r m ε) (hε : ε ≤ 1/4)
    (hs : transportCost n m ε (truncMass m (cycleTarget r c)) ≤ 1/2) :
    truncMass m (fun j => coeff n (residual n r (matchingCount (pairGraph p))) j -
      cycleTarget r c j) ≤ 2 * transportCost n m ε (truncMass m (cycleTarget r c)) := by
  have hh := column_inversion (coeff n (pairRatio p)) (cycleTarget r c)
    (cycleTarget_zero _ _) (composedMean_const hr) hD hU (clean_expansion hr hm hc ha) hε
  refine grid_log_transport hn hm (logError r (pairGraph p)) (cycleTarget_zero _ _)
    (e := 4 * ε * Real.exp (truncMass m (cycleTarget r c))) ?_ hs
  refine le_trans (le_of_eq ?_) hh
  exact truncMass_congr fun j hj => by rw [simple_exp_eq hr hp (hj.trans hm)]

end Virial.RandomMatching
