import Virial.VirialExpansion
import Virial.VolumeLimit
import Virial.Cells

/-!
# Thermodynamic limits for the three infinite contact graphs

Both placements of each graph give the same spectral pressure. The
periodic approximants use the translation lattices from the geometry.
-/

noncomputable section
open MeasureTheory
open scoped Classical

namespace Virial

open Spectral

variable {X T E : Type} [AddCommGroup T] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq X]
  {G : SimpleGraph X} [G.LocallyFinite] {p q : X → E} {L J : T →+ E}
  {apart : X → X → Prop} {sites n : ℕ} {gap outer outer' : ℝ}

/-- The two period systems have finite quotients at every multiplier ≥ 6.
For each root the same operator and measure witness both thermodynamic limits. -/
def Thermodynamics (G : SimpleGraph X) [G.LocallyFinite] (n : ℕ)
    (p : X → E) (L : T →+ E) (q : X → E) (J : T →+ E) : Prop :=
  (∀ k : ℕ, 6 ≤ k → Nonempty (Volume G p L k) ∧ Nonempty (Volume G q J k)) ∧
  ∀ r : X, ∃ A μ m, RootLaw G r n A μ ∧ VirialExpansion A μ (4 * n) m ∧
    Limits G p L μ (4 * n) ∧ Limits G q J μ (4 * n)

theorem Realization.thermodynamics (h : Realization G p apart L (n+1) sites gap outer)
    (h' : Realization G q apart J (n+1) sites gap outer') (hn : 1 ≤ n) :
    Thermodynamics G n p L q J := by
  refine ⟨fun _ hk => ⟨h.volume hk, h'.volume hk⟩, fun r => ?_⟩
  obtain ⟨A, μ, law⟩ := root_law hn h.regular r
  letI := law.probability
  obtain ⟨m, hm⟩ := law.expansion
  exact ⟨A, μ, m, law, hm, volume_limits h r law.selfAdjoint law.adjacency law.transform,
    volume_limits h' r law.selfAdjoint law.adjacency law.transform⟩

namespace Crystal

theorem thermodynamics_four :
    ∃ (q : Color 3 → EuclideanSpace ℝ (Fin 4))
      (J : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)),
      Gram q ∧ (∀ i, J (q i) = q (Shear.flip i)) ∧
      Thermodynamics (graph q) 3 (place q) (shifts q) (Shear.place q J) (Shear.shifts q J) := by
  obtain ⟨q, J, hq, hj, h, _, h', _⟩ := primitive_four
  exact ⟨q, J, hq, hj, Realization.thermodynamics (n := 3) h h' (by decide)⟩

theorem thermodynamics_six :
    ∃ (q : Color 4 → EuclideanSpace ℝ (Fin 6))
      (J : EuclideanSpace ℝ (Fin 6) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 6)),
      Gram q ∧ (∀ i, J (q i) = q (Shear.flip i)) ∧
      Thermodynamics (graph q) 4 (place q) (shifts q) (Shear.place q J) (Shear.shifts q J) := by
  obtain ⟨q, J, hq, hj, h, _, h', _⟩ := primitive_six
  exact ⟨q, J, hq, hj, Realization.thermodynamics (n := 4) h h' (by decide)⟩

end Crystal

theorem Hex.thermodynamics_six :
    Thermodynamics Hex.wiring.graph 3 Hex.place Hex.shifts Hex.Tilt.place Hex.Tilt.shifts :=
  Realization.thermodynamics (n := 3) Hex.primitive_six.1 Hex.primitive_six.2.2.1 (by decide)

end Virial
