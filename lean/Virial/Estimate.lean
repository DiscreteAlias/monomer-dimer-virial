import Virial.WalkBounds

/-! A short table plus a geometric remainder bounds every truncation
of the return polynomial, hence the full word majorant. -/
noncomputable section
namespace Virial.Certificate
open Crystal FirstReturn Half

def estimate (n h C : ℕ) (m : Mode) (rows : List (List ℕ)) (o s : ℝ) : ℝ :=
  (∑ j ∈ Finset.range h, score m (rows[j]?.getD []) (2*j+1) o s) +
    remainder n h C (max o s)

variable {X : Type*} [DecidableEq X] {n : ℕ} {w : Wiring X n}
  {c : Code n} [NeZero c.slots] (g : Good c) (p : Covers w c)
  (z : Center X) (a d : Color n) {o s : ℝ}

theorem pairs (m : Mode) (k : ℕ) :
    (∑ r ∈ Finset.range (2*k), paths (cross w) z m a o s r z a) =
      ∑ j ∈ Finset.range k, paths (cross w) z m a o s (2*j+1) z a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hz : paths (cross w) z m a o s (2*k) z a = 0 :=
      odd_zero m a w z z a _ (by simp)
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ _ (2*k),
      ih, hz, add_zero, Finset.sum_range_succ _ k]

include p g in
theorem estimate_bound (m : Mode) (hm : m = sharp ∨ m = flat) (l : ℕ)
    (h : c.letters.length^(2*(l+1)-1) < radix) (hl : 2*(l+1) ≤ 16)
    (hk : 1 < degree n) (ho : 0 ≤ o) (hs : 0 ≤ s) (hsub : (degree n-1)*max o s < 1)
    (k : ℕ) :
    polynomial w (!m.seam) o s (site z a) k (site z a) ≤
      estimate n (l+1) (collision c d (l+1)) m
        ((List.range (l+1)).map (fun j => row c m d (j+1))) o s := by
  have hj : m.joint = 0 := by rcases hm with rfl | rfl <;> rfl
  have hb : 0 ≤ max o s := le_max_of_le_left ho
  rw [polynomial_eq m a w hj]
  have hu := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun r => paths (cross w) z m a o s r z a)
    (Finset.range_mono (show k ≤ 2*(l+1+k) by omega))
    (fun i _ _ => paths_nn _ _ _ _ ho hs _ _ _)
  apply hu.trans
  rw [pairs z a m, Finset.sum_range_add, estimate]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro j hj'
    have hjl := Finset.mem_range.mp hj'
    have hp : 0 < c.letters.length := List.length_pos_of_mem (g.full d)
    have hc := (Nat.pow_le_pow_right hp (show 2*j+1 ≤ 2*(l+1)-1 by omega)).trans_lt h
    apply (short_bound g p z a d m hm ho hs j hc (by omega)).trans_eq
    have get : (List.range (l+1))[j]? = some j := by
      rw [List.getElem?_eq_getElem (by simpa using hjl), List.getElem_range]
    simp [List.getElem?_map, get]
  · obtain ⟨hsm, hle⟩ := all_later g p z a d l h hk hb hsub
    refine le_trans ?_ ((hsm.sum_le_tsum (Finset.range k) ?_).trans hle)
    · apply Finset.sum_le_sum
      intro j _
      apply (paths_max _ _ _ _ ho hs hj _ _ _).trans_eq
      rw [count, mul_assoc, ← pow_add, show 2*(l+1)-1+(2*j+2) = 2*(l+1+j)+1 by omega,
        show 2*(l+1)+(2*j+1) = 2*(l+1+j)+1 by omega]
    · intro j _
      exact mul_nonneg (mul_nonneg (paths_nn _ _ _ _ zero_le_one zero_le_one _ _ _)
        (pow_nonneg hb _)) (pow_nonneg hb _)

end Virial.Certificate
