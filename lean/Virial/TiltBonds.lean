import Virial.Tilt

/-!
# Generator displacements of the tilted lift

For a projected unit step the horizontal cost is a monic quadratic in P.
Its two remaining coefficients depend only on three labels. We check
integer lower bounds for its derivative and its value at P = 16/5 with
the kernel, then transfer those bounds to the actual stretch.
-/

noncomputable section

namespace Virial.Hex.Tilt

private def unitStep (l : Label) := H (jump 0 l)

private def delta (i j : Label) := H (body true 0 j - body false 0 i)

private def mixed (i j l : Label) : ℤ :=
  energy (unitStep l + delta i j) - energy (unitStep l) - energy (delta i j)

private theorem step_energy : ∀ (p : Bool) (j : Phase), energy (unitStep (p,j)) = 1 := by
  decide

private theorem quadratic (k m : Phase) (i j l : Label) :
    cost P (H (jump k l)) (H (body true m j - body false k i)) =
      P ^ 2 + P * (mixed i j l : ℝ) / 129 + (energy (delta i j) : ℝ) / 129 ^ 2 := by
  have hz : H (jump k l) = unitStep l := by
    rcases l with ⟨p, t⟩
    cases p <;> rfl
  have hw : H (body true m j - body false k i) = delta i j := by
    rcases i with ⟨p, u⟩
    rcases j with ⟨q, v⟩
    cases p <;> cases q <;> rfl
  have he : energy (unitStep l) = 1 := step_energy l.1 l.2
  rw [hz, hw]
  simp only [cost, mixed, he, Int.cast_sub, Int.cast_one, mul_one]

set_option maxHeartbeats 3000000 in
private theorem wrong_table :
    ∀ (p q t : Bool) (u v w : Phase), ¬ ((p,u) = (t,w) ∧ (q,v) = (t,w)) →
      -258 ≤ mixed (p,u) (q,v) (t,w) ∧
      -368022 ≤ 16 * 129 * mixed (p,u) (q,v) (t,w) + 5 * energy (delta (p,u) (q,v)) := by
  decide +kernel

/-- With at least one wrong label, adding vertical cost r² suffices
for squared distance six in the scaled coordinates. -/
theorem horizontal_wrong (k m : Phase) (i j l : Label) (h : ¬ (i = l ∧ j = l)) :
    6 - r ^ 2 ≤ cost P (H (jump k l)) (H (body true m j - body false k i)) := by
  have ht : -258 ≤ mixed i j l ∧
      -368022 ≤ 16 * 129 * mixed i j l + 5 * energy (delta i j) :=
    wrong_table i.1 j.1 l.1 i.2 j.2 l.2 h
  have hd : -258 ≤ (mixed i j l : ℝ) := by exact_mod_cast ht.1
  have he : -368022 ≤ 16 * 129 * (mixed i j l : ℝ) + 5 * (energy (delta i j) : ℝ) := by
    exact_mod_cast ht.2
  have hc := mul_nonneg (sub_nonneg.mpr P_bound.le) (sub_nonneg.mpr hd)
  rw [quadratic]
  linarith only [hc, he, P_bound, r_bounds.1, sq_nonneg (P - 16 / 5), sq_nonneg (r - 68 / 100)]

private theorem correct_table :
    ∀ (p : Bool) (t : Phase), mixed (p,t) (p,t) (p,t) = -512 ∧
      energy (delta (p,t) (p,t)) = 65537 := by
  decide

/-- On a matched horizontal projection the cost is independent of
the vertical translate. -/
theorem horizontal_correct (k m : Phase) (l : Label) :
    cost P (H (jump k l)) (H (body true m l - body false k l)) = 2 - r ^ 2 := by
  have ht : mixed l l l = -512 ∧ energy (delta l l) = 65537 := correct_table l.1 l.2
  rw [quadratic, ht.1, ht.2]
  norm_num
  linarith only [P_sq]

/-- The vertical offset cancels the 32/129 part of the center step. -/
theorem vertical_offset (k : Phase) (l : Label) :
    V (body true (phase false k l) l - body false k l) =
      -((32 : ℕ) • V (jump k l)) := by
  rcases l with ⟨p, j⟩
  revert k p j
  decide

set_option maxHeartbeats 3000000 in
/-- The two tilted triangles in every block retain all pairwise distances. -/
theorem within (k : Phase) (b : Bool) (i j : Label) :
    energy (body b k j - body b k i) =
      if i = j then 0 else if i.1 = j.1 then 3 * 129 ^ 2 else 2 * 129 ^ 2 := by
  rcases i with ⟨p, u⟩
  rcases j with ⟨q, v⟩
  revert k b p u q v
  decide +kernel

end Virial.Hex.Tilt
