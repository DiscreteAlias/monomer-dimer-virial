import Virial.Contacts

/-!
# Sharp distances for the two-coset crystals

Like sides differ by periods. For opposite sides the short vectors in
the translated lattice give precisely the candidate external matches.
Both nonedge minima have explicit witnesses in the cell of period zero.
-/

noncomputable section
open scoped InnerProductSpace

namespace Virial.Crystal
open Virial.BlockGeometry

variable {E : Type*} [NormedAddCommGroup E] {n : ℕ}

/-- The two sites belong to different blocks. -/
def Apart (q : Color n → E) (u v : Site q) : Prop :=
  u.1 ≠ v.1 ∨ u.2.1 ≠ v.2.1

variable [InnerProductSpace ℝ E] [NeZero n] {q : Color n → E}

private theorem like_sides (hn : n = 3 ∨ n = 4) (hq : Gram q)
    (x y : period q) (b : Bool) (i j : Color n)
    (ha : Apart q (x, b, i) (y, b, j)) :
    2 + Real.sqrt 2 ≤ dist (place q (x, b, i)) (place q (y, b, j)) ^ 2 := by
  have hxy : x ≠ y := by
    rcases ha with h | h
    · exact h
    · exact (h rfl).elim
  apply far hq
  simp only [raw, add_sub_add_right_eq_sub]
  apply period_gap hn hq ((period q).sub_mem y.property x.property)
  intro h
  exact hxy (Subtype.ext (sub_eq_zero.mp h).symm)

private theorem opposite_sides (hn : n = 3 ∨ n = 4) (hq : Gram q)
    (x y : period q) (i j : Color n)
    (h : ¬ (graph q).Adj (x, false, i) (y, true, j)) :
    2 + Real.sqrt 2 ≤ dist (place q (x, false, i)) (place q (y, true, j)) ^ 2 := by
  have hd : raw q (y, true, j) - raw q (x, false, i) - q (base n) = (y : E) - x := by
    change (y : E) + q (base n) - ((x : E) + 0) - q (base n) = (y : E) - x
    abel
  have hm : raw q (y, true, j) - raw q (x, false, i) - q (base n) ∈ period q := by
    rw [hd]
    exact (period q).sub_mem y.property x.property
  rcases coset_gap hn hq hm with ⟨k, hk⟩ | hfar
  · rw [dist_comm, dist_eq_norm, bridge_eq _ _ _ _ _ hk]
    apply wrong (by omega : 1 < n) hq
    rintro ⟨hi, hj⟩
    subst i
    subst j
    rw [hk] at hd
    have hy : y = x + delta q k := by
      apply Subtype.ext
      change (y : E) = (x : E) + (q k - q (base n))
      rw [hd]
      abel
    apply h
    exact Or.inr (congrArg (fun t : period q => (t, true, k)) hy)
  · exact far hq hfar

/-- Every nonedge between different blocks obeys the sharp interblock bound. -/
theorem interblock (hn : n = 3 ∨ n = 4) (hq : Gram q) {u v : Site q}
    (ha : Apart q u v) (h : ¬ (graph q).Adj u v) :
    2 + Real.sqrt 2 ≤ dist (place q u) (place q v) ^ 2 := by
  rcases u with ⟨x, b, i⟩
  rcases v with ⟨y, c, j⟩
  cases b <;> cases c
  · exact like_sides hn hq x y false i j ha
  · exact opposite_sides hn hq x y i j h
  · rw [dist_comm]
    exact opposite_sides hn hq y x j i (fun e => h e.symm)
  · exact like_sides hn hq x y true i j ha

private theorem same_half_sq (hn : n = 3 ∨ n = 4) (hq : Gram q)
    (x : period q) (b : Bool) (i j : Color n) (hij : i ≠ j) (hs : i.1 = j.1) :
    dist (place q (x, b, i)) (place q (x, b, j)) ^ 2 = optSq n := by
  rw [inside_sq hq, hq i j, if_neg hij, if_pos hs]
  rcases hn with rfl | rfl <;> norm_num [optSq]

/-- Every nonedge between distinct sites obeys the sharp global bound. -/
theorem lower (hn : n = 3 ∨ n = 4) (hq : Gram q) {u v : Site q}
    (hne : u ≠ v) (h : ¬ (graph q).Adj u v) :
    optSq n ≤ dist (place q u) (place q v) ^ 2 := by
  by_cases ha : Apart q u v
  · have hle : optSq n ≤ 2 := by rcases hn with rfl | rfl <;> norm_num [optSq]
    exact (hle.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))).trans
      (interblock hn hq ha h)
  rcases u with ⟨x, b, i⟩
  rcases v with ⟨y, c, j⟩
  have hxy : x = y := by
    by_contra h'
    exact ha (Or.inl h')
  have hbc : b = c := by
    by_contra h'
    exact ha (Or.inr h')
  subst y
  subst c
  have hij : i ≠ j := fun e => hne (by rw [e])
  have hs : i.1 = j.1 := by
    by_contra h'
    exact h (Or.inl ⟨rfl, rfl, h'⟩)
  exact (same_half_sq hn hq x b i j hij hs).ge

private theorem nonbond (hq : Gram q) {u v : Site q}
    (hd : 1 < dist (place q u) (place q v) ^ 2) : ¬ (graph q).Adj u v := by
  intro h
  rw [bond_unit hq h, one_pow] at hd
  exact (lt_irrefl _ hd)

/-- Two distinct ports in one half attain the global minimum. A single
wrong label from the opposite half attains the interblock minimum. -/
theorem exact_gaps (hn : n = 3 ∨ n = 4) (hq : Gram q) :
    (∃ u v : Site q, u ≠ v ∧ ¬ (graph q).Adj u v ∧
      dist (place q u) (place q v) ^ 2 = optSq n) ∧
    (∃ u v : Site q, Apart q u v ∧ ¬ (graph q).Adj u v ∧
      dist (place q u) (place q v) ^ 2 = 2 + Real.sqrt 2) := by
  constructor
  · let j : Color n := (false, ⟨1, by omega⟩)
    have hij : base n ≠ j := by
      intro e
      have he : (0 : ℕ) = 1 := congrArg (fun k : Color n => k.2.val) e
      exact Nat.zero_ne_one he
    have he := same_half_sq hn hq 0 false (base n) j hij rfl
    refine ⟨(0, false, base n), (0, false, j), ?_, ?_, he⟩
    · exact fun h => hij (congrArg (fun u : Site q => u.2.2) h)
    · apply nonbond hq
      rw [he]
      rcases hn with rfl | rfl <;> norm_num [optSq]
  · let k : Color n := (true, 0)
    have hd : raw q (0, true, k) - raw q (0, false, base n) = q (base n) := by
      simp [raw]
    have he : dist (place q (0, false, base n)) (place q (0, true, k)) ^ 2 =
        2 + Real.sqrt 2 := by
      rw [dist_comm, dist_eq_norm, bridge_eq _ _ _ _ _ hd, single_error hq,
        hq (base n) k]
      simp [base, k]
    refine ⟨(0, false, base n), (0, true, k), Or.inr ?_, ?_, he⟩
    · change false ≠ true
      decide
    · apply nonbond hq
      rw [he]
      linarith only [two_bounds.1]

end Virial.Crystal
