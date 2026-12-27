import Virial.TiltContacts
import Virial.TiltSymmetry
import Virial.Twisted

/-!
# The tilted degree-four graph in six dimensions

The same graph as the untilted example has squared interblock gap three.
The two placements use the same indexing of vertices and blocks.
-/

namespace Virial.Hex.Tilt

theorem six : Realization wiring.graph place Apart shifts 4 36 (3/2) 3 :=
  assemble cell e₁ (by decide) connected wiring.bipartite wiring.regular transitive
    (by norm_num) bond_unit lower interblock exact_gaps

end Virial.Hex.Tilt
