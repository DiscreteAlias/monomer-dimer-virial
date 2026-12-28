import Virial.RandomFullCoupling
import Virial.RandomGraphTable

/-!
# Couplings on the labelled graph space

The graph marginal is exactly uniform on the prescribed two parts. The
second marginal is the product of the Poisson masses on edge lengths
4, 6, ... up to the cutoff, with zeros in all other coordinates. Each
sequence of joint laws is chosen before the tolerances.
-/

noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching.Inventory

variable {n m r : ℕ} {c : ℝ}

def coefficientError (r : ℕ) (A : Adj n) (v : Vector m) :=
  ∑ j ∈ range (m+1), |coeff n (logError r A) j - cycleTarget r (extend v) j|

def coefficientControl (r : ℕ) (K : ℝ) (A : Adj n) (v : Vector m) : Prop :=
  graphObserved m A = v ∧ coefficientError r A v ≤ K * ((m:ℝ)^4/n)

def bothMaxima (r : ℕ) (a : ℝ) (A : Adj n) (v : Vector m) : Prop :=
  |maxError n (graphSeq n r (matchingCount A)) (dRef n r) -
    graphPrefix n r m (extend v)| / graphScale r n < a ∧
  |(n:ℝ) * maxError n (virialSeq (matchingCount A)) (uRef n r) -
    virialPrefix r m (extend v)| < a

theorem goodMass_graph {J : Table n r m} (hj : Marginals J) (K : ℝ) :
    goodMass J (K * prefixRate n m) ≤ graphEvent (graphTable J) (coefficientControl r K) := by
  apply onMatch_graph_lower hj (fun p v => prefixDistance m p (extend v) ≤ K * prefixRate n m)
  intro p hp h
  exact ⟨graphObserved_eq hp m,h⟩

/-- Logarithmic approximation in the prescribed-part graph law. -/
theorem graph_logarithmic_coupling (hr : 3 ≤ r) (hc : 0 < c)
    (hu : c < 1 / Real.log ((r:ℝ)-1)) :
    ∃ T : ∀ n, GraphTable n (logCut c n),
      (∀ᶠ n in atTop, GraphMarginals r (T n)) ∧
      ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
        1-δ < graphEvent (T n) (coefficientControl r K) := by
  obtain ⟨_,J,_,hj,hg⟩ := logarithmic_poisson hr hc hu
  refine ⟨fun n => graphTable (J n),?_,?_⟩
  · filter_upwards [eventually_ge_atTop r,hj] with n hn h
    exact graphTable_marginals hn h.1
  · intro δ hd
    obtain ⟨K,hK,h⟩ := hg δ hd
    refine ⟨K,hK,?_⟩
    filter_upwards [hj,h] with n h₁ h₂
    exact h₂.trans_le (goodMass_graph h₁.1 K)

/-- One joint law suffices for the coefficient comparison and for both
full maxima. The upper cutoff must reach beyond the moving graph window. -/
theorem graph_joint_poisson (hr : 3 ≤ r) (hc : 1 < c * Real.log r)
    (hu : c < 1 / Real.log ((r:ℝ)-1)) :
    ∃ T : ∀ n, GraphTable n (logCut c n),
      (∀ᶠ n in atTop, GraphMarginals r (T n)) ∧
      (∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
        1-δ < graphEvent (T n) (coefficientControl r K)) ∧
      ∀ δ a : ℝ, 0 < δ → 0 < a → ∀ᶠ n in atTop,
        1-δ < graphEvent (T n) (bothMaxima r a) := by
  obtain ⟨_,J,_,hj,hg,hm⟩ := full_joint_poisson hr hc hu
  refine ⟨fun n => graphTable (J n),?_,?_,?_⟩
  · filter_upwards [eventually_ge_atTop r,hj] with n hn h
    exact graphTable_marginals hn h.1
  · intro δ hd
    obtain ⟨K,hK,h⟩ := hg δ hd
    refine ⟨K,hK,?_⟩
    filter_upwards [hj,h] with n h₁ h₂
    exact h₂.trans_le (goodMass_graph h₁.1 K)
  · intro δ a hd ha
    filter_upwards [hj,hm δ a hd ha] with n h₁ h₂
    exact h₂.trans_le (onMatch_graph_lower h₁.1
      (fun p v => jointApprox (logCut c n) a p (extend v)) (bothMaxima r a) (fun _ _ h => h))

theorem graph_slope_exists (hr : 3 ≤ r) :
    ∃ c : ℝ, 1 < c * Real.log r ∧ c < 1 / Real.log ((r:ℝ)-1) := by
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hp := Real.log_pos (by linarith : 1 < (r:ℝ)-1)
  have hq := Real.log_pos (by linarith : 1 < (r:ℝ))
  have hl := Real.log_lt_log (by linarith : 0 < (r:ℝ)-1) (by linarith : (r:ℝ)-1 < r)
  obtain ⟨c,hc,hu⟩ := exists_between (one_div_lt_one_div_of_lt hp hl)
  exact ⟨c,(div_lt_iff₀ hq).mp hc,hu⟩

end Virial.RandomMatching.Inventory
