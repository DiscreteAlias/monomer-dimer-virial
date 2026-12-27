import Virial.CanonicalVolumes
import Virial.FourSigns
import Virial.SixSigns

/-! Fixed-cardinality interpretation for all three signed entropy
expansions, with the original graph, placements and spectral law. -/
noncomputable section
namespace Virial
open Spectral
open scoped Classical

variable {X T E : Type} [AddCommGroup T] [NormedAddCommGroup E] [DecidableEq X]

/-- One pair of signed coefficient sequences describes both primitive
placements. Each entropy is characterized by fixed-size counts. -/
def CanonicalThermodynamics (G : SimpleGraph X) [G.LocallyFinite] (n : ℕ)
    (p : X → E) (L : T →+ E) (q : X → E) (J : T →+ E) (ρ : ℝ) : Prop :=
  (∀ k : ℕ, 6 ≤ k → Nonempty (Volume G p L k) ∧ Nonempty (Volume G q J k)) ∧
  ∀ r : X, ∃ A μ m a, RootLaw G r n A μ ∧ PhysicalSeries A μ (4 * n) (n + 1) m a ∧
    CanonicalLimits G p L μ (4 * n) (n + 1) a ∧ CanonicalLimits G q J μ (4 * n) (n + 1) a ∧
    FourSigns m a ρ

theorem SignedThermodynamics.canonical [InnerProductSpace ℝ E]
    {G : SimpleGraph X} [G.LocallyFinite] {n : ℕ} {p q : X → E} {L J : T →+ E} {ρ : ℝ}
    {apart : X → X → Prop} {sites : ℕ} {gap outer outer' : ℝ}
    (ht : SignedThermodynamics G n p L q J ρ)
    (h : Realization G p apart L (n+1) sites gap outer)
    (h' : Realization G q apart J (n+1) sites gap outer') :
    CanonicalThermodynamics G n p L q J ρ := by
  refine ⟨ht.1,fun r => ?_⟩
  obtain ⟨A,μ,m,a,law,ex,hp,hq,signs⟩ := ht.2 r
  letI := law.probability
  exact ⟨A,μ,m,a,law,ex,
    hp.canonical h (fun k hk => (ht.1 k hk).1) law.moment_pos ex.range ex.entropy,
    hq.canonical h' (fun k hk => (ht.1 k hk).2) law.moment_pos ex.range ex.entropy,signs⟩

/-- Degree four in dimension six, with strict virial radius below 0.97. -/
theorem Hex.canonical_six :
    Realization Hex.wiring.graph Hex.place Hex.Apart Hex.shifts 4 36 (3/2) (5/2) ∧
    Primitive Hex.place Hex.shifts ∧
    Realization Hex.wiring.graph Hex.Tilt.place Hex.Apart Hex.Tilt.shifts 4 36 (3/2) 3 ∧
    Primitive Hex.Tilt.place Hex.Tilt.shifts ∧
    CanonicalThermodynamics Hex.wiring.graph 3 Hex.place Hex.shifts
      Hex.Tilt.place Hex.Tilt.shifts (97/100) := by
  obtain ⟨hp,hp',hq,hq',ht⟩ := Hex.signs_six
  exact ⟨hp,hp',hq,hq',ht.canonical hp hq⟩

namespace Crystal

/-- Degree five in dimension six, with strict virial radius below 0.94. -/
theorem canonical_six :
    ∃ (q : Color 4 → EuclideanSpace ℝ (Fin 6))
      (J : EuclideanSpace ℝ (Fin 6) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 6)),
      Gram q ∧ (∀ i, J (q i) = q (Shear.flip i)) ∧
      Realization (graph q) (place q) (Apart q) (shifts q) 5 16 (4/3) (2 + Real.sqrt 2) ∧
      Primitive (place q) (shifts q) ∧
      Realization (graph q) (Shear.place q J) (Apart q) (Shear.shifts q J) 5 16 (4/3) 3 ∧
      Primitive (Shear.place q J) (Shear.shifts q J) ∧
      CanonicalThermodynamics (graph q) 4 (place q) (shifts q)
        (Shear.place q J) (Shear.shifts q J) (94/100) := by
  obtain ⟨q,J,hq,hj,h,hp,h',hp',ht⟩ := signs_six
  exact ⟨q,J,hq,hj,h,hp,h',hp',ht.canonical h h'⟩

/-- Degree four in dimension four, strict virial radius below 0.9932. -/
theorem canonical_four :
    ∃ (q : Color 3 → EuclideanSpace ℝ (Fin 4))
      (J : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)),
      Gram q ∧ (∀ i, J (q i) = q (Shear.flip i)) ∧
      Realization (graph q) (place q) (Apart q) (shifts q) 4 12 (3/2) (2 + Real.sqrt 2) ∧
      Primitive (place q) (shifts q) ∧
      Realization (graph q) (Shear.place q J) (Apart q) (Shear.shifts q J) 4 12 (3/2) 3 ∧
      Primitive (Shear.place q J) (Shear.shifts q J) ∧
      CanonicalThermodynamics (graph q) 3 (place q) (shifts q)
        (Shear.place q J) (Shear.shifts q J) (9932/10000) := by
  obtain ⟨q,J,hq,hj,h,hp,h',hp',ht⟩ := signs_four
  exact ⟨q,J,hq,hj,h,hp,h',hp',ht.canonical h h'⟩

end Crystal
end Virial
