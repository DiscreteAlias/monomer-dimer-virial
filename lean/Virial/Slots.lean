import Virial.PackedDigits
import Virial.TableData
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-! The finite quotient keeps side, phase and one cyclic coordinate.
The coordinate is the negative of displacement from the initial vertex. -/
namespace Virial.Certificate
open Crystal

variable {n : ℕ} (c : Code n)

abbrev Vertex := State × ZMod c.slots

def source : Vertex c := (start, 0)

def jump (x : Vertex c) (i : Color n) : Vertex c :=
  (c.next x.1 i, x.2 - c.offset x.1 i)

structure Good : Prop where
  nodup : c.letters.Nodup
  full : ∀ i, i ∈ c.letters
  valid : ∀ s i, c.offset s i < c.slots ∧ c.next (c.next s i) i = s ∧
    (c.offset s i + c.offset (c.next s i) i = c.slots ∨
     c.offset s i + c.offset (c.next s i) i = 0)

instance : NeZero four.slots := ⟨by decide⟩
instance : NeZero five.slots := ⟨by decide⟩
instance : NeZero lift.slots := ⟨by decide⟩

theorem four_good : Good four := by
  constructor
  · decide +kernel
  · rw [Prod.forall]
    decide +kernel
  · simp only [Prod.forall]
    decide +kernel

theorem five_good : Good five := by
  constructor
  · decide +kernel
  · rw [Prod.forall]
    decide +kernel
  · simp only [Prod.forall]
    decide +kernel

theorem lift_good : Good lift := by
  constructor
  · decide +kernel
  · rw [Prod.forall]
    decide +kernel
  · simp only [Prod.forall]
    decide +kernel

variable {c} (g : Good c)
include g

theorem Good.back (x : Vertex c) (i : Color n) : jump c (jump c x i) i = x := by
  obtain ⟨_, ha, hb⟩ := g.valid x.1 i
  simp only [jump, ha, sub_sub, ← Nat.cast_add]
  rcases hb with h | h <;> simp [h, ZMod.natCast_self]

theorem Good.sum {A : Type*} [AddCommMonoid A] (f : Color n → A) :
    (c.letters.map f).sum = ∑ i, f i := by
  have hl (l : List (Color n)) (hn : l.Nodup) : (l.map f).sum = ∑ i ∈ l.toFinset, f i := by
    induction l with
    | nil => simp
    | cons i l ih =>
      obtain ⟨hm, hn⟩ := List.nodup_cons.mp hn
      simp [ih hn, hm]
  rw [hl _ g.nodup, show c.letters.toFinset = Finset.univ by
    ext i; simp [g.full i]]

theorem Good.slim_spin (m : Mode) (s : State) (i : Color n) {x b : ℕ} (h : Slim x b) :
    Slim (spin c m s i x) b := by
  simp only [spin, Nat.mul_assoc]
  exact h.rotate (Nat.mul_le_mul_left _ (g.valid s i).1.le)

omit g in
theorem digit_sub {N : ℕ} [NeZero N] (z : ZMod N) {k : ℕ} (hk : k < N) :
    (z - (k : ZMod N)).val = if z.val < k then N-k+z.val else z.val-k := by
  split
  next h =>
    have he : z - (k : ZMod N) = ((N-k+z.val : ℕ) : ZMod N) := by
      rw [Nat.cast_add, Nat.cast_sub hk.le, ZMod.natCast_self, ZMod.natCast_zmod_val]
      abel
    rw [he, ZMod.val_natCast_of_lt (by omega)]
  next h =>
    rw [ZMod.val_sub (by rw [ZMod.val_natCast_of_lt hk]; omega), ZMod.val_natCast_of_lt hk]

theorem Good.field_spin [NeZero c.slots] (m : Mode) (x : Vertex c) (i : Color n)
    (y t : ℕ) (ht : t < width m.split) :
    field (spin c m x.1 i y) (width m.split * x.2.val + t) =
      field y (width m.split * (jump c x i).2.val + t) := by
  have hk := (g.valid x.1 i).1
  have lt (a b : ℕ) (h : a < b) : width m.split * a + t < width m.split * b :=
    calc
      _ < width m.split * a + width m.split := Nat.add_lt_add_left ht _
      _ ≤ _ := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
  rw [spin, Nat.mul_assoc, Nat.mul_assoc bits,
    field_rotate _ _ _ _ (Nat.mul_le_mul_left _ hk.le), if_pos (lt _ _ x.2.val_lt)]
  simp only [jump, digit_sub x.2 hk]
  split
  next h =>
    rw [if_pos (show x.2.val < c.offset x.1 i from by
      by_contra! h'
      exact (not_le_of_gt h) ((Nat.mul_le_mul_left _ h').trans (Nat.le_add_right _ _))),
      Nat.mul_add, Nat.mul_sub, add_assoc]
  next h =>
    have hn : c.offset x.1 i ≤ x.2.val := le_of_not_gt fun h' => h (lt _ _ h')
    rw [if_neg (not_lt.mpr hn), Nat.mul_sub,
      Nat.add_sub_right_comm (Nat.mul_le_mul_left _ hn)]

omit g in
theorem select_eq (f : State → ℕ) (s : State) : select f s = f s := by
  rcases s with ⟨b,j⟩
  cases b <;> fin_cases j <;> rfl

def item (c : Code n) (m : Mode) (a : Color n) (r : ℕ) (s : State) (i j : Color n) :=
  if i = j ∧ m.joint ≠ r+1 then 0 else turn m i j (value c m a r (c.next s i) j)

omit g in
theorem item_slim (m : Mode) (a : Color n) (r : ℕ) (s : State) (i j : Color n)
    {b : ℕ} (h : Slim (value c m a r (c.next s i) j) b) : Slim (item c m a r s i j) b := by
  intro k
  unfold item turn
  split_ifs
  · simp
  · rw [show bits = bits * 1 from (Nat.mul_one _).symm, field_left]
    split
    · exact Nat.zero_le _
    apply h
  apply h

omit g in
theorem prev_small {r : ℕ} (h : c.letters.length^(r+1) < radix) :
    c.letters.length^r < radix := by
  by_cases he : c.letters.length = 0
  · cases r <;> simp [he, radix_gt, radix_pos]
  exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero he) (Nat.le_succ _)).trans_lt h

theorem Good.slim (m : Mode) (a : Color n) (r : ℕ) (s : State) (i : Color n)
    (h : c.letters.length^r < radix) : Slim (value c m a r s i) (c.letters.length^r) := by
  induction r generalizing s i with
  | zero =>
    rw [value, pow_zero]
    apply g.slim_spin
    intro k
    split <;> simp [field_one] <;> split <;> simp
  | succ r ih =>
    simp only [value, select_eq]
    apply g.slim_spin
    rw [pow_succ'] at h ⊢
    exact (field_list c.letters (item c m a r s i)
      (fun j => item_slim m a r s i j (ih _ _ (prev_small (c:=c) (by rwa [pow_succ'])))) h 0).2

theorem Good.transfer [NeZero c.slots] (m : Mode) (a : Color n) (r : ℕ) (x : Vertex c)
    (i : Color n) (t : ℕ) (ht : t < width m.split)
    (h : c.letters.length^(r+1) < radix) :
    field (value c m a (r+1) x.1 i) (width m.split * x.2.val + t) =
      ∑ j, field (item c m a r x.1 i j) (width m.split * (jump c x i).2.val + t) := by
  simp only [value, select_eq]
  rw [g.field_spin m x i _ _ ht, ← g.sum]
  exact (field_list c.letters (item c m a r x.1 i)
    (fun j => item_slim m a r x.1 i j (g.slim m a r _ _ (prev_small (c:=c) h)))
    (by rwa [← pow_succ']) _).1

end Virial.Certificate
