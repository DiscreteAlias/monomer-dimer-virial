import Virial.Periodic
import Virial.HexContacts
import Virial.HexPeriods
import Virial.HexSymmetry

/-!
# The degree-four graph in six dimensions

This is the untilted lift with 36 sites per exhibited cell. Its matching
is fixed by the phase of the black endpoint.
-/

noncomputable section

namespace Virial.Hex

def shifts : Triple →+ Space := embed.comp shift

private def indices : Triple × (Phase × Bool × Label) ≃ Site where
  toFun u := ((u.2.1,u.1),u.2.2)
  invFun u := (u.1.2,u.1.1,u.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem cell : Cell place shifts 36 := by
  refine Cell.make (p := place) (L := shifts) indices ?_ ?_ ?_ ?_
  · simp [Label, Crystal.Color, Phase]
  · rintro t ⟨k,b,i⟩
    change embed (shift t + motif b k i) = embed (shift t) + embed (shift 0 + motif b k i)
    rw [map_zero, zero_add, map_add]
  · change Submodule.span ℝ (Set.range (fun z => embed (shift z))) = ⊤
    exact full_rank
  · exact shift_discrete

/-- An infinite transitive Euclidean contact graph in six dimensions
with degree four and global nonedge minimum √(3/2). -/
theorem six : Realization wiring.graph place Apart shifts 4 36 (3/2) (5/2) :=
  assemble cell e₁ (by decide) connected wiring.bipartite wiring.regular transitive
    (by norm_num) bond_unit lower interblock exact_gaps

end Virial.Hex
