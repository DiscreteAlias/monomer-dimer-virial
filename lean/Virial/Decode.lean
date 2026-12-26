import Virial.Slots
import Virial.Transfer

/-! From integer coefficients to weighted return estimates. -/
noncomputable section
namespace Virial.Certificate
open Crystal

variable {n : ℕ} {c : Code n} [NeZero c.slots] (g : Good c)

include g in
theorem Good.last (m : Mode) (a : Color n) (o s : ℝ) (x : Vertex c) (i : Color n) :
    paths (jump c) (source c) m a o s 0 x i =
      (field (value c m a 0 x.1 i) (width m.split * x.2.val + 0) : ℝ) := by
  have hw : 0 < width m.split := by unfold width; split <;> decide
  rw [paths, value, g.field_spin _ _ _ _ _ hw]
  have hzero (y : ZMod c.slots) : y.val = 0 ↔ y = 0 := by
    constructor
    · intro h
      rw [← ZMod.natCast_zmod_val y, h, Nat.cast_zero]
    rintro rfl
    exact ZMod.val_zero
  simp only [source, Prod.ext_iff, jump, add_zero]
  split_ifs <;> simp [field_one, hzero, hw.ne'] at * <;> split_ifs <;> simp_all <;> tauto

include g in
theorem Good.uniform (m : Mode) (hm : m.split = false) (a : Color n)
    (r : ℕ) (x : Vertex c) (i : Color n) (h : c.letters.length^r < radix) :
    paths (jump c) (source c) m a 1 1 r x i =
      (field (value c m a r x.1 i) (width m.split * x.2.val + 0) : ℝ) := by
  induction r generalizing x i with
  | zero => exact g.last _ _ _ _ _ _
  | succ r ih =>
    rw [paths, g.transfer m a r x i 0 (by rw [hm]; decide) h, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih _ _ (prev_small (c:=c) h)]
    simp only [price, ite_self, one_mul, item, turn, hm, Bool.false_and, Bool.false_eq_true,
      if_false, jump]
    split <;> simp

def evaluate (f : ℕ → ℕ) (r : ℕ) (o s : ℝ) : ℝ :=
  ∑ t ∈ Finset.range (r+1), (f t : ℝ) * o^t * s^(r-t)

def segment (x p : ℕ) (t : ℕ) := field x (width true * p + t)

theorem evaluate_turn {o s : ℝ} (ho : 0 ≤ o) (hs : 0 ≤ s)
    (i j : Color n) (r x p : ℕ) :
    price i j o s * evaluate (segment x p) r o s ≤
      evaluate (segment (turn sharp i j x) p) (r+1) o s := by
  unfold price evaluate
  split
  next hij =>
    simp only [turn, sharp, hij, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, if_false]
    rw [Finset.sum_range_succ _ (r+1), Finset.mul_sum]
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply Finset.sum_le_sum
    intro t ht
    have := Finset.mem_range.mp ht
    rw [show r+1-t = r-t+1 by omega, pow_succ]
    exact le_of_eq (by ring)
  next hij =>
    have hb : (i.1 != j.1) = true := by simpa using hij
    simp only [turn, sharp, hb, Bool.and_true, if_true]
    rw [Finset.sum_range_succ' _ (r+1), Finset.mul_sum]
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply Finset.sum_le_sum
    intro t _
    have he : segment (x <<< bits) p (t+1) = segment x p t := by
      unfold segment
      rw [show bits = bits*1 from (Nat.mul_one _).symm, field_left, ← Nat.add_assoc,
        if_neg (by omega), Nat.add_sub_cancel]
    rw [he, pow_succ, Nat.succ_sub_succ_eq_sub]
    exact le_of_eq (by ring)

include g in
theorem Good.weighted {o s : ℝ} (ho : 0 ≤ o) (hs : 0 ≤ s) (a : Color n)
    (r : ℕ) (x : Vertex c) (i : Color n) (h : c.letters.length^r < radix) (hr : r < 16) :
    paths (jump c) (source c) sharp a o s r x i ≤
      evaluate (segment (value c sharp a r x.1 i) x.2.val) r o s := by
  induction r generalizing x i with
  | zero =>
    rw [g.last]
    simp [evaluate, segment, sharp]
  | succ r ih =>
    rw [paths, evaluate]
    conv =>
      rhs
      arg 2
      ext t
      unfold segment
    have hsum : (∑ t ∈ Finset.range (r+1+1),
        (field (value c sharp a (r+1) x.1 i) (width true * x.2.val + t) : ℝ) *
          o^t * s^(r+1-t)) =
        ∑ j, evaluate (segment (item c sharp a r x.1 i j) (jump c x i).2.val) (r+1) o s := by
      unfold evaluate segment
      rw [Finset.sum_comm (s := Finset.univ)]
      apply Finset.sum_congr rfl
      intro t ht
      have hw : t < width sharp.split := by
        change t < 16
        have := Finset.mem_range.mp ht
        omega
      rw [g.transfer sharp a r x i t hw h, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
    rw [hsum]
    apply Finset.sum_le_sum
    intro j _
    unfold item
    split
    · unfold evaluate
      exact Finset.sum_nonneg fun _ _ => by positivity
    exact (mul_le_mul_of_nonneg_left (ih (jump c x i) j (prev_small (c:=c) h) (by omega))
      (by unfold price; split <;> assumption)).trans (evaluate_turn ho hs _ _ _ _ _)

end Virial.Certificate
