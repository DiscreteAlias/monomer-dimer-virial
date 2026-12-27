import Virial.Twisted
import Virial.Primitive

/-!
# Primitivity of the untilted six-dimensional lift

The oriented B₀ bond at the black origin has a vertical component.
Among all oriented bonds its displacement identifies the phase, side
and label of its source. Only translation by the exhibited periods
can carry that bond to a parallel copy with the same orientation.
-/

namespace Virial.Hex

private def source : Site := ((0,0), false, true, 0)
private def target : Site := ((0,0), true, true, 0)
private def displacement : Triple := point target - point source

private theorem source_edge : wiring.graph.Adj source target :=
  Or.inr (by decide +kernel : target = wiring.mate source)

set_option maxHeartbeats 1000000 in
private theorem marker_internal :
    ∀ (k : Phase) (b p q : Bool) (i j : Phase),
      motif b k (q,j) - motif b k (p,i) ≠ displacement := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem marker_external :
    ∀ (k : Phase) (b p : Bool) (i : Phase),
      shift (inc b k (p,i)) + motif (!b) (phase b k (p,i)) (p,i) - motif b k (p,i) =
        displacement → k = 0 ∧ b = false ∧ p = true ∧ i = 0 := by
  decide +kernel

private theorem source_orbit (x y : Site) (he : wiring.graph.Adj x y)
    (hd : place y - place x = place target - place source) :
    ∃ t, place x = shifts t + place source := by
  have h : point y - point x = displacement := by
    apply injective_embed
    rw [displacement, map_sub, map_sub]
    exact hd
  rcases x with ⟨⟨k,z⟩, b, p, i⟩
  rcases y with ⟨u, c, q, j⟩
  change ((k,z) = u ∧ b = c ∧ p ≠ q) ∨
    (u,c,q,j) = wiring.mate ((k,z),b,p,i) at he
  rcases he with ⟨hu, hb, _⟩ | hm
  · subst u
    subst c
    change shift z + motif b k (q,j) - (shift z + motif b k (p,i)) = displacement at h
    rw [add_sub_add_left_eq_sub] at h
    exact (marker_internal k b p q i j h).elim
  · rw [hm] at h
    change shift (z + inc b k (p,i)) + motif (!b) (phase b k (p,i)) (p,i) -
      (shift z + motif b k (p,i)) = displacement at h
    rw [map_add, add_assoc, add_sub_add_left_eq_sub] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := marker_external k b p i h
    refine ⟨z, ?_⟩
    change embed (shift z + motif false 0 (true,0)) =
      embed (shift z) + embed (shift 0 + motif false 0 (true,0))
    rw [map_zero, zero_add, map_add]

/-- The 36-site cell uses the full translation group of the point set. -/
theorem primitive : Virial.Primitive place shifts :=
  Virial.primitive_of_edge six source target source_edge source_orbit

end Virial.Hex
