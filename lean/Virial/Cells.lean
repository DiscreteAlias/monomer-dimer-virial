import Virial.CrystalPrimitive
import Virial.HexPrimitive
import Virial.TiltPrimitive

/-!
# Primitive cells of all six infinite placements

Each pair below shares its exact contact graph. Each period count is for
the full group of translation symmetries of the indicated point set.
-/

noncomputable section

namespace Virial.Crystal

/-- The 12-site cell in four dimensions, with both choices of interblock gap. -/
theorem primitive_four :
    ∃ (q : Color 3 → EuclideanSpace ℝ (Fin 4))
      (J : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)),
      Gram q ∧ (∀ i, J (q i) = q (Shear.flip i)) ∧
      Realization (graph q) (place q) (Apart q) (shifts q) 4 12
        (3 / 2) (2 + Real.sqrt 2) ∧
      Primitive (place q) (shifts q) ∧
      Realization (graph q) (Shear.place q J) (Apart q) (Shear.shifts q J) 4 12 (3 / 2) 3 ∧
      Primitive (Shear.place q J) (Shear.shifts q J) := by
  obtain ⟨q,hq,hs,hp⟩ := frame_four
  obtain ⟨J,hJ⟩ := Shear.swap_exists hq hs
  rw [show (3 / 2 : ℝ) = BlockGeometry.optSq 3 by norm_num [BlockGeometry.optSq]]
  exact ⟨q,J,hq,hJ,radial (.inl rfl) hq hs hp, radial_primitive (.inl rfl) hq hs hp,
    Shear.realize (.inl rfl) hq hs hp hJ, shear_primitive (.inl rfl) hq hs hp hJ⟩

/-- The 16-site cell in six dimensions, with both choices of interblock gap. -/
theorem primitive_six :
    ∃ (q : Color 4 → EuclideanSpace ℝ (Fin 6))
      (J : EuclideanSpace ℝ (Fin 6) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 6)),
      Gram q ∧ (∀ i, J (q i) = q (Shear.flip i)) ∧
      Realization (graph q) (place q) (Apart q) (shifts q) 5 16
        (4 / 3) (2 + Real.sqrt 2) ∧
      Primitive (place q) (shifts q) ∧
      Realization (graph q) (Shear.place q J) (Apart q) (Shear.shifts q J) 5 16 (4 / 3) 3 ∧
      Primitive (Shear.place q J) (Shear.shifts q J) := by
  obtain ⟨q,hq,hs,hp⟩ := frame_six
  obtain ⟨J,hJ⟩ := Shear.swap_exists hq hs
  rw [show (4 / 3 : ℝ) = BlockGeometry.optSq 4 by norm_num [BlockGeometry.optSq]]
  exact ⟨q,J,hq,hJ,radial (.inr rfl) hq hs hp, radial_primitive (.inr rfl) hq hs hp,
    Shear.realize (.inr rfl) hq hs hp hJ, shear_primitive (.inr rfl) hq hs hp hJ⟩

end Virial.Crystal

namespace Virial.Hex

/-- The 36-site cell of both placements of the six-dimensional lift. -/
theorem primitive_six :
    Realization wiring.graph place Apart shifts 4 36 (3/2) (5/2) ∧
    Primitive place shifts ∧
    Realization wiring.graph Tilt.place Apart Tilt.shifts 4 36 (3/2) 3 ∧
    Primitive Tilt.place Tilt.shifts :=
  ⟨six, primitive, Tilt.six, Tilt.primitive⟩

end Virial.Hex
