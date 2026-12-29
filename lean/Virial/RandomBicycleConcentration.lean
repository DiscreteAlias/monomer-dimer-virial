import Virial.RandomBicycleLimit
import Virial.RandomBicycleNoise

/-!
# Concentration for the conditioned degree-nine experiment

Only the enumeration input is left open in this implication. The
deviation is from the unconditioned expectation. Relating the statistic
to a single matching count and distinguishing its two centring means
are separate tasks.
-/
noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching.Bicycle
open Inverse Inverse.Estimation Inverse.Lift Inverse.Noise Inverse.Bass

variable {ι : Type*} {A B M ε : ℝ} {k e : ℕ} {F : Base 9}

theorem raw_concentration {size : ℕ → ℕ} (P : ∀ N, Law (Pairing (size N) 9))
    (hε : 0 < ε)
    (hV : Tendsto (fun N => variance (P N) (order N) / signal N ^ 2) atTop (𝓝 0)) :
    Tendsto (fun N => eventMass (P N) (largeDeviation (P N) (order N) (ε * signal N)))
      atTop (𝓝 0) := by
  have h := hV.div_const (ε^2)
  rw [zero_div] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => event_nonneg _ _) ?_ h
  filter_upwards [eventually_gt_atTop 0] with N hn
  have hh := chebyshev (P N) (order N) (mul_pos hε (signal_pos hn))
  rwa [mul_pow,mul_comm (ε^2),← div_div] at hh

def keep : ℝ := 49/50
theorem keep_pos : 0 < keep := by norm_num [keep]
theorem keep_le : keep ≤ 1 := by norm_num [keep]

def beforeNine (F : Base 9) := rawNine F keep_pos.le

def afterNine (F : Base 9) (N : ℕ) :=
  experiment F (by decide) keep_pos.le (sheets N)

theorem noisy_concentration (hF : F.order = 48)
    (hm : 0 ≤ M) (ha : 0 ≤ A) (hb : 1 ≤ B)
    (h : ∀ᶠ N in atTop, Nonempty (Enumeration ι (beforeNine F N) (order N)
      N (cost M k (order N)) rate A B e)) (hε : 0 < ε) :
    Tendsto (fun N => eventMass (afterNine F N)
      (largeDeviation (beforeNine F N) (order N) (ε * signal N))) atTop (𝓝 0) := by
  have hv := relative_variance (size := sheets) (beforeNine F) hm ha hb h
  exact conditional_transfer (size := sheets) (beforeNine F)
    (fun N => largeDeviation (beforeNine F N) (order N) (ε * signal N)) (Real.exp_pos _)
    (simplicity_limit hF keep_pos keep_le) (raw_concentration (size := sheets) _ hε hv)

end Virial.RandomMatching.Bicycle
