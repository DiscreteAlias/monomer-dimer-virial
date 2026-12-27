import Virial.Periodic
import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Consequences of a Euclidean realization

Record the translation group as a lattice in the sense of mathlib and
lift the ambient transitivity statement to graph automorphisms.
-/

noncomputable section

namespace Virial

variable {E V T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup T] {p : V → E} {L : T →+ E} {m : ℕ}

namespace Cell

/-- The actual period vectors inside the real coordinate space. -/
def vectors (L : T →+ E) : Submodule ℤ E where
  carrier := Set.range L
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x + y, map_add _ _ _⟩
  smul_mem' := by
    rintro a _ ⟨x,rfl⟩
    exact ⟨a • x, map_zsmul _ _ _⟩

theorem discrete_vectors (h : Cell p L m) : DiscreteTopology (vectors L) := by
  refine discreteTopology_iff_isOpen_singleton_zero.mpr
    ⟨Metric.ball (0 : E) (1/2), Metric.isOpen_ball, ?_⟩
  ext x
  rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff]
  constructor
  · intro hx
    obtain ⟨t, ht⟩ := x.property
    by_cases hz : t = 0
    · subst t
      apply Subtype.ext
      change (x : E) = 0
      exact ht.symm.trans (map_zero L)
    · rw [← ht] at hx
      nlinarith only [hx, h.discrete t hz, norm_nonneg (L t)]
  · rintro rfl
    change ‖(0 : E)‖ < 1/2
    norm_num

theorem rank [FiniteDimensional ℝ E] (h : Cell p L m) :
    Module.finrank ℤ (vectors L) = Module.finrank ℝ E := by
  letI : DiscreteTopology (vectors L) := h.discrete_vectors
  letI : IsZLattice ℝ (vectors L) := ⟨h.spans⟩
  exact ZLattice.rank ℝ (vectors L)

end Cell

namespace Realization

variable {G : SimpleGraph V} [G.LocallyFinite] {apart : V → V → Prop}
  {degree : ℕ} {gap outer : ℝ}

/-- Each required vertex move is an automorphism induced by an
ambient Euclidean symmetry. -/
theorem automorphism (h : Realization G p apart L degree m gap outer) (u v : V) :
    ∃ (g : G ≃g G) (f : E ≃ᵢ E), g u = v ∧ ∀ w, p (g w) = f (p w) := by
  obtain ⟨f,hf,hu⟩ := h.transitive u v
  have ex (z : V) : ∃ w, p w = f (p z) := hf.1 (show p z ∈ Set.range p from ⟨z, rfl⟩)
  choose a ha using ex
  have bij : Function.Bijective a := by
    constructor
    · intro x y e
      apply h.oneToOne
      apply f.injective
      rw [← ha, ← ha, e]
    · intro y
      obtain ⟨_,⟨x,rfl⟩,e⟩ := hf.2.2 (show p y ∈ Set.range p from ⟨y,rfl⟩)
      exact ⟨x, h.oneToOne ((ha x).trans e)⟩
  let g : G ≃g G :=
    { Equiv.ofBijective a bij with
      map_rel_iff' := by
        intro x y
        change G.Adj (a x) (a y) ↔ G.Adj x y
        rw [h.contact, h.contact, ha, ha, f.dist_eq] }
  exact ⟨g, f, h.oneToOne ((ha u).trans hu), ha⟩

end Realization

end Virial
