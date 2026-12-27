import Virial.Periodic
import Virial.Attainment
import Virial.Frames
import Virial.Symmetry

/-!
# The infinite radial crystals in dimensions four and six

The conclusions are unconditional. The existential quantifier selects
a concrete frame in the stated number of Euclidean coordinates.
-/

noncomputable section

namespace Virial.Crystal
open Virial.BlockGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} [NeZero n] {q : Color n → E}

def shifts (q : Color n → E) : period q →+ E where
  toFun t := (1 + Real.sqrt 2) • (t : E)
  map_zero' := by simp
  map_add' := by intros; simp [smul_add]

theorem cell (hn : n = 3 ∨ n = 4) (hq : Gram q)
    (hp : Submodule.span ℝ (period q : Set E) = ⊤) :
    Cell (place q) (shifts q) (4 * n) := by
  apply Cell.make (Equiv.refl ((period q) × Bool × Color n))
  · simp [Color]; ring
  · rintro t ⟨b,i⟩
    change place q (t, b, i) = (1 + Real.sqrt 2) • (t : E) + place q (0, b, i)
    simp [place, raw, smul_add, add_assoc]
  · apply top_unique
    rw [← hp]
    apply Submodule.span_le.mpr
    intro x hx
    have hpos : 0 < 1 + Real.sqrt 2 := by positivity
    apply (Submodule.smul_mem_iff_of_isUnit _ (isUnit_iff_ne_zero.mpr hpos.ne')).mp
    exact Submodule.subset_span ⟨(⟨x, hx⟩ : period q), rfl⟩
  · intro x hx
    have h := period_gap hn hq x.property (fun e => hx (Subtype.ext e))
    change 1 / 2 ≤ ‖(1 + Real.sqrt 2) • (x : E)‖ ^ 2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]
    have h₂ : 1 ≤ (1 + Real.sqrt 2) ^ 2 := by nlinarith only [two_bounds.1]
    linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖(x : E)‖), h]

theorem radial [FiniteDimensional ℝ E] (hn : n = 3 ∨ n = 4) (hq : Gram q)
    (hs : Submodule.span ℝ (Set.range q) = ⊤) (hp : Submodule.span ℝ (period q : Set E) = ⊤) :
    Realization (graph q) (place q) (Apart q) (shifts q) (n + 1) (4 * n)
      (optSq n) (2 + Real.sqrt 2) := by
  have hne : delta q (true, 0) ≠ 0 := by
    intro h
    have e : q (true,0) - q (base n) = 0 := congrArg Subtype.val h
    have ef := hq.distinct (by omega) (sub_eq_zero.mp e)
    exact (show true ≠ false by decide) (congrArg Prod.fst ef)
  exact assemble (cell hn hq hp) _ hne (connected q) (wiring q).bipartite
    (wiring q).regular (transitive hq hs)
    (by rcases hn with rfl | rfl <;> norm_num [optSq])
    (bond_unit hq) (lower hn hq) (interblock hn hq) (exact_gaps hn hq)

/-- Degree four, twelve sites per period cell and both sharp squared gaps. -/
theorem four :
    ∃ q : Color 3 → EuclideanSpace ℝ (Fin 4), Gram q ∧
      Realization (graph q) (place q) (Apart q) (shifts q) 4 12
        (3 / 2) (2 + Real.sqrt 2) := by
  obtain ⟨q, hq, hs, hp⟩ := frame_four
  refine ⟨q, hq, ?_⟩
  rw [show (3 / 2 : ℝ) = optSq 3 by norm_num [optSq]]
  exact radial (.inl rfl) hq hs hp

/-- Degree five, sixteen sites per period cell and both sharp squared gaps. -/
theorem six :
    ∃ q : Color 4 → EuclideanSpace ℝ (Fin 6), Gram q ∧
      Realization (graph q) (place q) (Apart q) (shifts q) 5 16
        (4 / 3) (2 + Real.sqrt 2) := by
  obtain ⟨q, hq, hs, hp⟩ := frame_six
  refine ⟨q, hq, ?_⟩
  rw [show (4 / 3 : ℝ) = optSq 4 by norm_num [optSq]]
  exact radial (.inr rfl) hq hs hp

end Virial.Crystal
