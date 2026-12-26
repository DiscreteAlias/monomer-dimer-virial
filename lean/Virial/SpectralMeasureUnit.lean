import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# The resolvent off the real line
-/

namespace Virial.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded self-adjoint operator has real spectrum. -/
theorem resolvent_unit {A : H →L[ℂ] H} (ha : IsSelfAdjoint A) {z : ℂ} (hz : z.im ≠ 0) :
    IsUnit (algebraMap ℂ (H →L[ℂ] H) z - A) :=
  spectrum.notMem_iff.mp fun h => hz (ha.im_eq_zero_of_mem_spectrum h)

end Virial.Spectral
