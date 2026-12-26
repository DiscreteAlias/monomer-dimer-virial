import Virial.Hex

/-!
# Short vectors in the Eisenstein planes

The quadratic form is integral. A unit horizontal displacement lies in
one plane and determines a signed label. A nonzero change of the vertical
period in a matching displacement costs squared length at least four.
-/

namespace Virial.Hex

private theorem coord_bound (a : Plane) : a.1 ^ 2 + a.2 ^ 2 ≤ 2 * sq a := by
  unfold Hex.sq
  linarith only [sq_nonneg (a.1 - a.2)]

theorem sq_nonneg_hex (a : Plane) : 0 ≤ sq a := by
  linarith only [coord_bound a, sq_nonneg a.1, sq_nonneg a.2]

theorem sq_pos (a : Plane) (h : a ≠ 0) : 1 ≤ sq a := by
  by_contra hn
  have hs : sq a ≤ 0 := by omega
  apply h
  apply Prod.ext
  · change a.1 = 0
    apply sq_eq_zero_iff.mp
    linarith only [coord_bound a, hs, sq_nonneg a.1, sq_nonneg a.2]
  · change a.2 = 0
    apply sq_eq_zero_iff.mp
    linarith only [coord_bound a, hs, sq_nonneg a.1, sq_nonneg a.2]

private theorem small_coord (x y : ℤ) (h : x ^ 2 + y ^ 2 ≤ 2) :
    x = -1 ∨ x = 0 ∨ x = 1 := by
  have hlo : -1 ≤ x := by
    by_contra hn
    have hx : x ≤ -2 := by omega
    linarith only [h, hx, sq_nonneg y, sq_nonneg (x + 2)]
  have hhi : x ≤ 1 := by
    by_contra hn
    have hx : 2 ≤ x := by omega
    linarith only [h, hx, sq_nonneg y, sq_nonneg (x - 2)]
  omega

private theorem signed_root (a : Plane) (h : sq a = 1) :
    ∃ j : Phase, a = root j ∨ -a = root j := by
  obtain ⟨x, y⟩ := a
  have hc : x ^ 2 + y ^ 2 ≤ 2 := by simpa [h] using coord_bound (x, y)
  have hx := small_coord x y hc
  have hy := small_coord y x (by rw [add_comm]; exact hc)
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    revert h <;> decide

/-- The only unit displacements in the two horizontal factors are signed offsets. -/
theorem unit_horizontal (a b : Plane) (h : sq a + sq b = 1) :
    ∃ i : Label, (a = (offset i).1 ∧ b = (offset i).2.1) ∨
      (-a = (offset i).1 ∧ -b = (offset i).2.1) := by
  by_cases ha : a = 0
  · subst a
    have hb : sq b = 1 := by simpa [Hex.sq] using h
    obtain ⟨j, hj | hj⟩ := signed_root b hb
    · exact ⟨(true, j), Or.inl ⟨rfl, hj⟩⟩
    · exact ⟨(true, j), Or.inr ⟨neg_zero, hj⟩⟩
  · have hb : b = 0 := by
      by_contra hn
      have h₁ := sq_pos a ha
      have h₂ := sq_pos b hn
      omega
    subst b
    have ha' : sq a = 1 := by simpa [Hex.sq] using h
    obtain ⟨j, hj | hj⟩ := signed_root a ha'
    · exact ⟨(false, j), Or.inl ⟨hj, rfl⟩⟩
    · exact ⟨(false, j), Or.inr ⟨hj, neg_zero⟩⟩

private theorem parallelogram (z u : Plane) :
    2 * sq (z + 3 • u) + 2 * sq z = sq (2 • z + 3 • u) + 9 * sq u := by
  simp [Hex.sq, nsmul_eq_mul]
  ring

private theorem jump_vertical_unit :
    ∀ (k : Phase) (c : Bool) (j : Phase), sq (jump k (c, j)).2.2 = 1 := by decide

/-- The vertical term in a parallel but unmatched lift has squared length at least four. -/
theorem vertical (k : Phase) (i : Label) (u : Plane) (h : u ≠ 0) :
    4 ≤ sq ((jump k i).2.2 + 3 • u) := by
  have h₁ : sq (jump k i).2.2 = 1 := jump_vertical_unit k i.1 i.2
  have h₂ := sq_pos u h
  have h₃ := sq_nonneg_hex (2 • (jump k i).2.2 + 3 • u)
  have h₄ := parallelogram (jump k i).2.2 u
  omega

end Virial.Hex
