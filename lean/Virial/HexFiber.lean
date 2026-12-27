import Virial.HexNetwork

/-!
# Horizontal projections of the six-dimensional lift

For a plane vector a + bω, the integer a + b represents its residue modulo
1 - ω. The first horizontal residue determines the phase, and the sum of
the horizontal residues determines the side.
-/

namespace Virial.Hex

private def aug (u : Plane) : ℤ := u.1 + u.2

private theorem aug_sub (u v : Plane) : aug (u - v) = aug u - aug v := by
  change u.1 - v.1 + (u.2 - v.2) = u.1 + u.2 - (v.1 + v.2)
  ring

private theorem first_sum (x : Index) (b : Bool) :
    aug (center x b).1 = 3 * x.2.1.2 + (x.1.val : ℤ) := by
  cases b <;> simp [aug, center, lattice, piMul, rep] <;> ring

private theorem side_sum (x : Index) (b : Bool) :
    aug (center x b).1 + aug (center x b).2.1 =
      3 * (x.2.1.2 + x.2.2.1.2) + (if b then 1 else 0) := by
  cases b <;> simp [aug, center, lattice, piMul, rep] <;> ring

private theorem pi_inj : Function.Injective piMul := by
  intro u v h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change u.1 + u.2 = v.1 + v.2 at h₁
  change 2 * u.2 - u.1 = 2 * v.2 - v.1 at h₂
  exact Prod.ext (by omega) (by omega)

/-- A vertical fiber has a single side and phase, with distinct heights
separated by a nonzero multiple of three in the Eisenstein plane. -/
theorem fiber (x y : Index) (b c : Bool)
    (h : (center y c).1 = (center x b).1)
    (g : (center y c).2.1 = (center x b).2.1) :
    b = c ∧ (x = y ∨ ∃ u : Plane, u ≠ 0 ∧ (center y c).2.2 - (center x b).2.2 = 3 • u) := by
  have hs := side_sum y c
  rw [h, g, side_sum] at hs
  have hbc : b = c := by cases b <;> cases c <;> simp at hs ⊢ <;> omega
  subst c
  refine ⟨rfl, ?_⟩
  have hp := first_sum y b
  rw [h, first_sum] at hp
  have hk : x.1 = y.1 := by
    apply Fin.ext
    have hx : x.1.val < 3 := x.1.isLt
    have hy : y.1.val < 3 := y.1.isLt
    omega
  change piMul y.2.1 + (rep b y.1).1 = piMul x.2.1 + (rep b x.1).1 at h
  change piMul y.2.2.1 + (rep b y.1).2.1 = piMul x.2.2.1 + (rep b x.1).2.1 at g
  rw [hk] at h g
  have ha := pi_inj (add_right_cancel h)
  have hb := pi_inj (add_right_cancel g)
  by_cases hz : y.2.2.2 - x.2.2.2 = 0
  · exact Or.inl (Prod.ext hk (Prod.ext ha.symm (Prod.ext hb.symm (sub_eq_zero.mp hz).symm)))
  · refine Or.inr ⟨_, hz, ?_⟩
    change (piMul y.2.1 - piMul y.2.2.1 + 3 • y.2.2.2 + (rep b y.1).2.2) -
      (piMul x.2.1 - piMul x.2.2.1 + 3 • x.2.2.2 + (rep b x.1).2.2) = _
    rw [hk, ha, hb, smul_sub]
    abel

private theorem offset_sum :
    ∀ p : Bool, ∀ j : Phase, aug (offset (p, j)).1 + aug (offset (p, j)).2.1 = 1 ∨
      aug (offset (p, j)).1 + aug (offset (p, j)).2.1 = -2 := by
  decide

/-- A positive horizontal unit jump must go from black to white. -/
theorem orient (x y : Index) (b c : Bool) (i : Label)
    (h : (center y c).1 - (center x b).1 = (offset i).1)
    (g : (center y c).2.1 - (center x b).2.1 = (offset i).2.1) :
    b = false ∧ c = true := by
  rcases i with ⟨p, j⟩
  have hi := offset_sum p j
  rw [← h, ← g, aug_sub, aug_sub] at hi
  have hx := side_sum x b
  have hy := side_sum y c
  cases b <;> cases c <;> simp at hx hy ⊢ <;> omega

end Virial.Hex
