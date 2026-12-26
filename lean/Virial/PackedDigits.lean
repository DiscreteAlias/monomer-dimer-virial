import Virial.PackedWalk

/-! Exact digit arithmetic for the packed transfer. A uniform per-slot
bound rules out every carry, including carries through lower slots. -/
namespace Virial.Certificate

theorem radix_gt : 1 < radix := by decide
theorem radix_pos : 0 < radix := Nat.zero_lt_of_lt radix_gt

theorem pow_radix (k : ℕ) : radix^k = 2^(bits*k) := by
  simp only [radix, Nat.shiftLeft_eq, one_mul, pow_mul]

theorem field_eq (x j : ℕ) : field x j = x / radix^j % radix := by
  rw [field, Nat.shiftRight_eq_div_pow, pow_radix]

@[simp] theorem field_zero (j : ℕ) : field 0 j = 0 := by simp [field_eq]

theorem field_one (j : ℕ) : field 1 j = if j = 0 then 1 else 0 := by
  cases j with
  | zero => simp [field_eq, Nat.mod_eq_of_lt radix_gt]
  | succ j =>
    have h : 1 < radix^(j+1) := one_lt_pow₀ radix_gt (Nat.succ_ne_zero _)
    simp [field_eq, Nat.div_eq_of_lt h]

def Slim (x b : ℕ) : Prop := ∀ j, field x j ≤ b

variable {x y b d : ℕ}

theorem Slim.mono (hx : Slim x b) (h : b ≤ d) : Slim x d := fun j => (hx j).trans h

theorem field_add (hx : Slim x b) (hy : Slim y d) (h : b+d < radix) (j : ℕ) :
    field (x+y) j = field x j + field y j := by
  have ht (i : ℕ) : x/radix^i % radix + y/radix^i % radix < radix := by
    rw [← field_eq, ← field_eq]
    exact (Nat.add_le_add (hx i) (hy i)).trans_lt h
  have hd (i : ℕ) : (x+y)/radix^i = x/radix^i + y/radix^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ih, Nat.add_div radix_pos,
        if_neg (not_le.mpr (ht i)), add_zero, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  rw [field_eq, hd, Nat.add_mod, Nat.mod_eq_of_lt (ht j), field_eq, field_eq]

theorem field_list {ι : Type*} (l : List ι) (f : ι → ℕ) (hf : ∀ i, Slim (f i) b)
    (h : l.length*b < radix) (j : ℕ) :
    field (l.map f).sum j = (l.map fun i => field (f i) j).sum ∧ Slim (l.map f).sum (l.length*b) := by
  induction l with
  | nil => simp [Slim]
  | cons i l ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm] at h ⊢
    have ht := (ih (by omega)).2
    simp only [List.map_cons, List.sum_cons]
    constructor
    · rw [field_add (hf i) ht h, (ih (by omega)).1]
    intro k
    rw [field_add (hf i) ht h]
    exact Nat.add_le_add (hf i k) (ht k)

theorem field_mod (x k j : ℕ) :
    field (x % radix^k) j = if j < k then field x j else 0 := by
  rw [field_eq, field_eq]
  split
  next h =>
    have hd : radix^j * radix ∣ radix^k := by
      rw [← pow_succ]
      exact pow_dvd_pow _ h
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ hd]
  next h =>
    have hx : x % radix^k < radix^j := (Nat.mod_lt _ (pow_pos radix_pos _)).trans_le
      (Nat.pow_le_pow_right radix_pos (le_of_not_gt h))
    rw [Nat.div_eq_of_lt hx, Nat.zero_mod]

theorem field_right (x k j : ℕ) : field (x / radix^k) j = field x (k+j) := by
  rw [field_eq, field_eq, Nat.div_div_eq_div_mul, pow_add]

theorem field_join (x y k j : ℕ) (hy : y < radix^k) :
    field (x * radix^k + y) j = if j < k then field y j else field x (j-k) := by
  split
  next h =>
    rw [← show field ((x*radix^k+y) % radix^k) j = field (x*radix^k+y) j by
      rw [field_mod, if_pos h]]
    rw [Nat.mul_comm x, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
  next h =>
    have he : (x * radix^k + y) / radix^k = x := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (pow_pos radix_pos _), Nat.div_eq_of_lt hy,
        zero_add]
    conv => rhs; lhs; rw [← he]
    rw [field_right, Nat.add_sub_of_le (le_of_not_gt h)]

theorem field_left (x k j : ℕ) :
    field (x <<< (bits*k)) j = if j < k then 0 else field x (j-k) := by
  rw [Nat.shiftLeft_eq, ← pow_radix]
  simpa using field_join x 0 k j (pow_pos radix_pos k)

theorem field_rotate (x size k j : ℕ) (hk : k ≤ size) :
    field (rotate (bits*size) (bits*k) x) j =
      if j < k then field x (size-k+j) else if j < size then field x (j-k) else 0 := by
  have hmask (y n : ℕ) : y &&& ((1 <<< (bits*n))-1) = y % radix^n := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod, pow_radix]
  rw [rotate, ← Nat.mul_sub, hmask, hmask, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, ← pow_radix, ← pow_radix,
    field_join _ _ _ _ (Nat.mod_lt _ (pow_pos radix_pos _))]
  rw [field_mod, field_mod, field_right]
  split_ifs <;> first | rfl | omega

theorem Slim.rotate (hx : Slim x b) {k N : ℕ} (hk : k ≤ N) :
    Slim (Certificate.rotate (bits*N) (bits*k) x) b := by
  intro j
  rw [field_rotate _ _ _ _ hk]
  split_ifs <;> first | apply hx | omega

end Virial.Certificate
