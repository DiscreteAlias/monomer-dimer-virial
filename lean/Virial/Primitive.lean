import Virial.Periodic

/-!
# Detecting a primitive cell by one oriented edge

If the initial point of a particular edge displacement is unique modulo
the exhibited periods, every translation of the entire point set must
belong to that period group. No assumption that translations preserve
block labels or their centers is needed.
-/

namespace Virial

variable {E V T : Type*} [NormedAddCommGroup E] [AddCommGroup T]

/-- The image of L is exactly the full group of translations preserving
the point set. -/
def Primitive (p : V → E) (L : T →+ E) : Prop :=
  ∀ d : E, (∀ x, d + x ∈ Set.range p ↔ x ∈ Set.range p) ↔ d ∈ Set.range L

variable [InnerProductSpace ℝ E]
  {G : SimpleGraph V} [G.LocallyFinite] {p : V → E} {apart : V → V → Prop}
  {L : T →+ E} {degree m : ℕ} {gap outer : ℝ}

theorem primitive_of_edge (h : Realization G p apart L degree m gap outer)
    (u v : V) (e : G.Adj u v)
    (hs : ∀ x y, G.Adj x y → p y - p x = p v - p u → ∃ t, p x = L t + p u) :
    Primitive p L := by
  intro d
  constructor
  · intro hd
    obtain ⟨x,hx⟩ := (hd (p u)).mpr ⟨u, rfl⟩
    obtain ⟨y,hy⟩ := (hd (p v)).mpr ⟨v, rfl⟩
    have he : G.Adj x y := by
      rw [h.contact, hx, hy, dist_add_left]
      exact (h.contact u v).mp e
    obtain ⟨t, ht⟩ := hs x y he (by rw [hy,hx,add_sub_add_left_eq_sub])
    exact ⟨t, add_right_cancel (ht.symm.trans hx)⟩
  · rintro ⟨t,rfl⟩
    exact h.periods.translated t

end Virial
