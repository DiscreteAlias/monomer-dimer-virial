import Virial.RandomStreamVariance
import Virial.RandomVarianceScale

/-!
# Limiting variance of the centered linear term on the Poisson sequence

The normalization agrees with the coefficient identity in
RandomBinomialProfile. The variance here is the measure-theoretic
variance of a random variable, with all Poisson marginals realized.
-/

noncomputable section
open Filter Topology
namespace Virial.RandomMatching.Profile

variable {r : ℕ}

theorem linear_variance_limit (hr : 3 ≤ r) :
    Tendsto (fun k : ℕ => ProbabilityTheory.variance (fun z : ℕ → ℕ =>
      linear r k (fun i => z i) / (k:ℝ)^(1/4:ℝ)) (Inventory.stream hr))
      atTop (𝓝 (varianceConstant r)) := by
  refine (variance_scale_limit hr).congr fun k => ?_
  simp_rw [scaled_linear]
  exact (Inventory.stream_variance hr k (scaledWeight r k)).symm

end Virial.RandomMatching.Profile
