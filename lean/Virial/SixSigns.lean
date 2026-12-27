import Virial.SixPhysical
import Virial.SignedThermodynamics

/-! Both signs for the virial and entropy coefficients of the two
six-dimensional graphs. Each theorem keeps the physical sequences
and both thermodynamic limits tied to the same root measure. -/
noncomputable section
open scoped Classical

namespace Virial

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
