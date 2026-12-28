import Virial.RandomLiftPorts

/-! Existence of a uniform law for a concrete edge labelling.
The edge types are ordered from the left part to the right part. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift
open Estimation Bass

variable {n r N D : ℕ} {F : Base r} {u v : Stub n r → Fin D}

def flatLaw (u v : Stub n r → Fin D) (ht : (types u v).Nonempty) : Law (Pairing n r) where
  mass p := if ∀ x, v (p x) = u x then ((types u v).card:ℝ)⁻¹ else 0
  nonneg p := by split <;> positivity
  total := by
    rw [(summable_fintype _).hasSum_iff,tsum_fintype]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast (card_pos.mpr ht).ne' : ((types u v).card:ℝ) ≠ 0)

end Virial.RandomMatching.Inverse.Lift
