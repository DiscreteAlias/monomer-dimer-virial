import Virial.SixPhysical
import Virial.Thermodynamics

/-! Both signs for the virial and entropy coefficients of the two
six-dimensional graphs. Each theorem keeps the physical sequences
and both thermodynamic limits tied to the same root measure. -/
noncomputable section
open MeasureTheory
open scoped Classical

namespace Virial
open Spectral

/-- The stated cutoff alone gives a usable exponential scale for each sign.
The actual radius is strictly smaller, so its value need not be known. -/
theorem Spectral.FourSigns.at_cutoff {m a : ℕ → ℝ} {ρ : ℝ}
    (h : FourSigns m a ρ) (hρ : ρ < 1) :
    ∀ c : ℕ → ℝ, c = m ∨ c = -m ∨ c = a ∨ c = -a →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, (1/ρ) ^ φ j < c (φ j) := by
  obtain ⟨R,hR,hlt,_,hm,hn,ha,hb⟩ := h
  have h₁ : 1 < 1 / ρ := by
    rw [lt_div_iff₀ (hR.trans hlt), one_mul]
    exact hρ
  have h₂ : 1 / ρ < 1 / R := one_div_lt_one_div_of_lt hR hlt
  rintro c (rfl|rfl|rfl|rfl)
  · exact hm.2 _ h₁ h₂
  · exact hn.2 _ h₁ h₂
  · exact ha.2 _ h₁ h₂
  · exact hb.2 _ h₁ h₂

variable {X T E : Type} [AddCommGroup T] [NormedAddCommGroup E] [DecidableEq X]

/-- The same witnesses provide the limits for both placements and the four sign estimates. -/
def SignedThermodynamics (G : SimpleGraph X) [G.LocallyFinite] (n : ℕ)
    (p : X → E) (L : T →+ E) (q : X → E) (J : T →+ E) (ρ : ℝ) : Prop :=
  (∀ k : ℕ, 6 ≤ k → Nonempty (Volume G p L k) ∧ Nonempty (Volume G q J k)) ∧
  ∀ r : X, ∃ A μ m a, RootLaw G r n A μ ∧ PhysicalSeries A μ (4 * n) (n + 1) m a ∧
    Limits G p L μ (4 * n) ∧ Limits G q J μ (4 * n) ∧ FourSigns m a ρ

theorem Thermodynamics.with_signs {G : SimpleGraph X} [G.LocallyFinite] {n : ℕ}
    {p q : X → E} {L J : T →+ E} {ρ : ℝ} (h : Thermodynamics G n p L q J)
    (step : ∀ r A μ m a, RootLaw G r n A μ → PhysicalSeries A μ (4 * n) (n + 1) m a →
      FourSigns m a ρ) :
    SignedThermodynamics G n p L q J ρ := by
  refine ⟨h.1,fun r => ?_⟩
  obtain ⟨A,μ,m,a,law,ex,hp,hq⟩ := h.2 r
  exact ⟨A, μ, m, a, law, ex, hp, hq, step r A μ m a law ex⟩

/-- Degree four in dimension six, with strict virial radius below 0.97. -/
theorem Hex.signs_six :
    Realization Hex.wiring.graph Hex.place Hex.Apart Hex.shifts 4 36 (3/2) (5/2) ∧
    Primitive Hex.place Hex.shifts ∧
    Realization Hex.wiring.graph Hex.Tilt.place Hex.Apart Hex.Tilt.shifts 4 36 (3/2) 3 ∧
    Primitive Hex.Tilt.place Hex.Tilt.shifts ∧
    SignedThermodynamics Hex.wiring.graph 3 Hex.place Hex.shifts
      Hex.Tilt.place Hex.Tilt.shifts (97/100) := by
  obtain ⟨hp,hp',hq,hq'⟩ := Hex.primitive_six
  exact ⟨hp,hp',hq,hq',Hex.thermodynamics_six.with_signs
    (fun _ _ _ _ _ law ex => Grid.lift_signs law ex)⟩

namespace Crystal

/-- Degree five in dimension six, with strict virial radius below 0.94. -/
theorem signs_six :
    ∃ (q : Color 4 → EuclideanSpace ℝ (Fin 6))
      (J : EuclideanSpace ℝ (Fin 6) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 6)),
      Gram q ∧ (∀ i, J (q i) = q (Shear.flip i)) ∧
      Realization (graph q) (place q) (Apart q) (shifts q) 5 16 (4/3) (2 + Real.sqrt 2) ∧
      Primitive (place q) (shifts q) ∧
      Realization (graph q) (Shear.place q J) (Apart q) (Shear.shifts q J) 5 16 (4/3) 3 ∧
      Primitive (Shear.place q J) (Shear.shifts q J) ∧
      SignedThermodynamics (graph q) 4 (place q) (shifts q)
        (Shear.place q J) (Shear.shifts q J) (94/100) := by
  obtain ⟨q,J,hq,hj,h,hp,h',hp'⟩ := primitive_six
  have ht := Realization.thermodynamics (n:=4) h h' (by decide)
  exact ⟨q,J,hq,hj,h,hp,h',hp',ht.with_signs (fun _ _ _ _ _ law ex => Grid.five_signs hq law ex)⟩

end Crystal
end Virial
