import Virial.WalkBounds
import Mathlib.Tactic.FieldSimp

/-! Integer evaluation of the rows and the tail. The scale is arbitrary,
so the inequalities apply in particular at the replay scale 10^18. -/
namespace Virial.Certificate.Fixed
open Half

def up (x y : ℕ) := x / y + if x % y = 0 then 0 else 1

theorem up_least (x y t : ℕ) (hy : 0 < y) : up x y ≤ t ↔ x ≤ t * y := by
  have he := Nat.div_add_mod x y
  rw [Nat.mul_comm y] at he
  have hr := Nat.mod_lt x hy
  constructor
  · intro h
    unfold up at h
    split at h
    · next hz =>
      rw [hz, add_zero] at he
      rw [← he]
      exact Nat.mul_le_mul_right _ h
    have hm := Nat.mul_le_mul_right y h
    rw [Nat.succ_mul] at hm
    omega
  intro h
  by_contra! hn
  unfold up at hn
  split at hn
  · have hm := Nat.mul_le_mul_right y (show t+1 ≤ x/y by omega)
    rw [Nat.succ_mul] at hm
    omega
  have hm := Nat.mul_le_mul_right y (show t ≤ x/y by omega)
  omega

theorem round_up (x y : ℕ) (hy : 0 < y) : (x : ℝ)/y ≤ up x y := by
  rw [div_le_iff₀ (by exact_mod_cast hy : (0:ℝ) < y)]
  exact_mod_cast (up_least x y (up x y) hy).mp le_rfl

def numerator (m : Mode) (xs : List ℕ) (r O S : ℕ) :=
  if m.split then ∑ t ∈ Finset.range (r+1), xs[t]?.getD 0 * O^t * S^(r-t)
  else xs[0]?.getD 0 * (max O S)^r

def tail (k h C Q b : ℕ) :=
  up (C * b^(2*h-1) * (k*b)^2) (Q^(2*h-2) * k * (Q^2 - (k*b)^2))

theorem max_scale (O S Q : ℕ) (hq : 0 < Q) :
    max ((O:ℝ)/Q) ((S:ℝ)/Q) = ↑(max O S) / (Q:ℝ) := by
  have hp : (0:ℝ) < Q := by exact_mod_cast hq
  rcases le_total O S with h|h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast h) hp.le)]
  rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast h) hp.le)]

theorem row_scale (m : Mode) (xs : List ℕ) (r O S Q : ℕ) (hq : 0 < Q) :
    score m xs r ((O:ℝ)/Q) ((S:ℝ)/Q) = (numerator m xs r O S : ℝ) / (Q:ℝ)^r := by
  unfold score numerator
  split
  · rw [evaluate, Nat.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro t ht
    have ht' := Finset.mem_range.mp ht
    rw [div_pow, div_pow, ← mul_div_assoc _ ((O:ℝ)^t), div_mul_div_comm,
      ← pow_add, show t+(r-t) = r by omega]
    simp only [Nat.cast_mul, Nat.cast_pow]
  rw [max_scale _ _ _ hq, div_pow, ← mul_div_assoc]
  simp only [Nat.cast_mul, Nat.cast_pow]

theorem row_bound (m : Mode) (xs : List ℕ) (j O S Q : ℕ) (hq : 0 < Q) :
    score m xs (2*j+1) ((O:ℝ)/Q) ((S:ℝ)/Q) ≤
      (up (numerator m xs (2*j+1) O S) (Q^(2*j)) : ℝ) / Q := by
  rw [row_scale _ _ _ _ _ _ hq, pow_succ, ← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [Nat.cast_pow] using round_up (numerator m xs (2*j+1) O S)
    (Q^(2*j)) (pow_pos hq _)

theorem tail_bound (n h C Q b : ℕ) (hn : 0 < n) (hh : 0 < h)
    (hsub : (2*n-1)*b < Q) :
    remainder n h C ((b:ℝ)/Q) ≤ (tail (2*n-1) h C Q b : ℝ) / Q := by
  let k := 2*n-1
  have hk : 0 < k := by unfold k; omega
  have hq : 0 < Q := (Nat.zero_le _).trans_lt hsub
  have hsq : (k*b)^2 < Q^2 := Nat.pow_lt_pow_left hsub (by decide)
  have hd : 0 < Q^(2*h-2) * k * (Q^2 - (k*b)^2) :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hq _) hk) (Nat.sub_pos_of_lt hsq)
  have he : degree n - 1 = (k:ℝ) := by
    change degree n - 1 = ((2*n-1 : ℕ):ℝ)
    rw [Nat.cast_sub (by omega)]
    simp [degree, Crystal.Color, Fintype.card_prod]
  have hp : 0 < (Q:ℝ)^2 - ((k:ℝ)*b)^2 := sub_pos.mpr (by exact_mod_cast hsq)
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast hq
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  have hf : 1 - (k * ((b:ℝ)/Q))^2 =
      ((Q:ℝ)^2 - ((k:ℝ)*b)^2) / (Q:ℝ)^2 := by
    field_simp
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (round_up (C * b^(2*h-1) * (k*b)^2) (Q^(2*h-2)*k*(Q^2 - (k*b)^2)) hd) hQ.le)
  rw [remainder, he, hf]
  simp only [Nat.cast_mul, Nat.cast_sub hsq.le, Nat.cast_pow, show 2*h-1 = 2*h-2+1 by omega,
    pow_succ _ (2*h-2), div_pow]
  apply le_of_eq
  field_simp
  <;> ring

end Virial.Certificate.Fixed
