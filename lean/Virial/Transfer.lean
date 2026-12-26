import Virial.PackedWalk
import Virial.WordMajorant

/-! Weighted paths with a prescribed initial color, indexed by number of turns.
The seam is optional, and one specified junction can admit a reversal. -/
noncomputable section
namespace Virial.Certificate
open Crystal FirstReturn

variable {n : ℕ} {V U : Type*} [DecidableEq V] [DecidableEq U]
variable (J : V → Color n → V) (z : V) (m : Mode) (a : Color n) (o s : ℝ)

def price (i j : Color n) (o s : ℝ) := if i.1 = j.1 then s else o

def paths : ℕ → V → Color n → ℝ
  | 0, x, i => if J x i = z ∧ (m.seam = false ∨ i ≠ a) then 1 else 0
  | r+1, x, i => ∑ j : Color n, if i = j ∧ m.joint ≠ r+1 then 0 else
      price i j o s * paths r (J x i) j

variable {o s} (ho : 0 ≤ o) (hs : 0 ≤ s)
include ho hs in
theorem paths_nn (r : ℕ) (x : V) (i : Color n) : 0 ≤ paths J z m a o s r x i := by
  induction r generalizing x i with
  | zero => rw [paths]; split <;> norm_num
  | succ r ih =>
    rw [paths]
    apply Finset.sum_nonneg
    intro j _
    split
    · exact le_rfl
    exact mul_nonneg (by unfold price; split <;> assumption) (ih _ _)

include ho hs in
theorem paths_max (hj : m.joint = 0) (r : ℕ) (x : V) (i : Color n) :
    paths J z m a o s r x i ≤ paths J z flat a 1 1 r x i * (max o s)^r := by
  induction r generalizing x i with
  | zero =>
    simp only [paths, flat, pow_zero, mul_one, true_or, and_true]
    split_ifs <;> norm_num <;> tauto
  | succ r ih =>
    rw [paths, paths, pow_succ, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    simp only [flat, hj, price, ite_self]
    split_ifs <;> try simp
    all_goals
      first
      | exact (mul_le_mul (le_max_right o s) (ih _ _) (paths_nn J z m a ho hs _ _ _)
          (le_max_of_le_left ho)).trans_eq (by ring)
      | exact (mul_le_mul (le_max_left o s) (ih _ _) (paths_nn J z m a ho hs _ _ _)
          (le_max_of_le_left ho)).trans_eq (by ring)

include ho hs in
theorem paths_map (L : U → Color n → U) (f : V → U) (σ : Equiv.Perm (Color n))
    (hf : ∀ x i, f (J x i) = L (f x) (σ i))
    (hp : ∀ i j, (σ i).1 = (σ j).1 ↔ i.1 = j.1)
    (r : ℕ) (x : V) (i : Color n) :
    paths J z m a o s r x i ≤ paths L (f z) m (σ a) o s r (f x) (σ i) := by
  induction r generalizing x i with
  | zero =>
    rw [paths, paths, ← hf]
    simp only [ne_eq, σ.injective.eq_iff]
    split
    next h => rw [if_pos ⟨congrArg f h.1, h.2⟩]
    split <;> norm_num
  | succ r ih =>
    rw [paths, paths, ← Equiv.sum_comp σ (fun j => if σ i = j ∧ m.joint ≠ r+1 then
      0 else price (σ i) j o s * paths L (f z) m (σ a) o s r (L (f x) (σ i)) j)]
    apply Finset.sum_le_sum
    intro j _
    simp only [σ.injective.eq_iff, price, hp, ← hf]
    split
    · exact le_rfl
    exact mul_le_mul_of_nonneg_left (ih _ _) (by split <;> assumption)

variable {X : Type*} [DecidableEq X] (w : Wiring X n)
def cross (w : Wiring X n) (x : Center X) (i : Color n) : Center X :=
  (w.step x.2 i x.1, !x.2)

theorem odd_zero (z x : Center X) (i : Color n) (r : ℕ)
    (hp : (if r % 2 = 0 then x.2 else !x.2) = z.2) :
    paths (cross w) z m a o s r x i = 0 := by
  induction r generalizing x i with
  | zero =>
    have he : cross w x i ≠ z := by
      simp only [Nat.zero_mod, if_true] at hp
      intro h
      have hh : (!x.2) = z.2 := congrArg Prod.snd h
      simp [hp] at hh
    simp [paths, he]
  | succ r ih =>
    rw [paths]
    apply Finset.sum_eq_zero
    intro j _
    have hh : (if r % 2 = 0 then (cross w x i).2 else !(cross w x i).2) = z.2 := by
      by_cases h : r % 2 = 0
      · simpa [cross, h, show (r+1)%2 ≠ 0 by omega] using hp
      simpa [cross, h, show (r+1)%2 = 0 by omega] using hp
    simp [ih _ j hh]

theorem polynomial_eq (hj : m.joint = 0) (z : Center X) (k : ℕ) (x : Center X) (i : Color n) :
    polynomial w (!m.seam) o s (site z a) k (site x i) =
      ∑ r ∈ Finset.range k, paths (cross w) z m a o s r x i := by
  induction k generalizing x i with
  | zero => simp [polynomial]
  | succ k ih =>
    rw [polynomial, Finset.sum_range_succ']
    change (if cross w x i = z ∧ ((!m.seam) = true ∨ site (cross w x i) i ≠ site z a)
      then 1 else 0) + (∑ j ∈ Finset.univ.erase i, price i j o s *
        polynomial w (!m.seam) o s (site z a) k (site (cross w x i) j)) = _
    rw [add_comm]
    conv => rhs; rhs; rw [paths]
    congr 1
    · simp only [ih, Finset.mul_sum, paths, hj, Nat.zero_ne_add_one, not_false_eq_true,
        and_true]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      symm
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), if_pos rfl, add_zero]
      apply Finset.sum_congr rfl
      intro j hj'
      rw [if_neg (Ne.symm (Finset.mem_erase.mp hj').1)]
    · by_cases h : cross w x i = z
      · simp [h, (site_inj z).eq_iff]
      simp [h]

end Virial.Certificate
