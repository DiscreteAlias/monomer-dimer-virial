import Virial.HalfKernel


/-! Drop the two join constraints, but keep the full nonbacktracking
condition inside each of the three pieces. -/
noncomputable section
namespace Virial.Certificate.Half
open Crystal FirstReturn
variable {V : Type*} {n : ℕ} [DecidableEq V] (J : V → Color n → V) (z : V) (a : Color n)

theorem closed (r : ℕ) (x : V) (i : Color n) :
    paths J z flat a 1 1 r x i = walk J (point z) r x i := by
  induction r generalizing x i with
  | zero => simp [paths, flat, walk, point]
  | succ r ih =>
    rw [paths, walk, step]
    have h : flat.joint ≠ r+1 := by change 0 ≠ _; omega
    simp only [ne_eq, h, not_false_eq_true, and_true, price, ite_self, one_mul, ih]

theorem below_joint (h r : ℕ) (hr : r < h) (x : V) (i : Color n) :
    paths J z (square h) a 1 1 r x i = walk J (point z) r x i := by
  induction r generalizing x i with
  | zero => simp [paths, square, walk, point]
  | succ r ih =>
    rw [paths, walk, step]
    have hh : (square h).joint ≠ r+1 := ne_of_gt hr
    simp only [ne_eq, hh, not_false_eq_true, and_true, price, ite_self, one_mul, ih (by omega)]

theorem open_joint (d r : ℕ) (x : V) (i : Color n) :
    paths J z (square (d+1)) a 1 1 (d+1+r) x i =
      walk J (D J d (point z)) r x i := by
  induction r generalizing x i with
  | zero =>
    rw [add_zero, paths, walk, D]
    have hh : (square (d+1)).joint = d+1 := rfl
    simp only [hh, ne_eq, not_true_eq_false, and_false, if_false, price, ite_self, one_mul,
      below_joint J z a _ d (Nat.lt_succ_self d)]
  | succ r ih =>
    rw [← Nat.add_assoc, paths, walk, step]
    have hh : (square (d+1)).joint ≠ d+1+r+1 := by change d+1 ≠ _; omega
    simp only [ne_eq, hh, not_false_eq_true, and_true, price, ite_self, one_mul, ih]

variable [Fintype V] (back : ∀ x i, J (J x i) i = x)

include back in
theorem squares (d : ℕ) :
    (∑ i, paths J z (square (d+1)) a 1 1 (2*(d+1)-1) z i) =
      ∑ x, (K J d z x)^2 := by
  rw [show 2*(d+1)-1 = d+1+d by omega]
  simp_rw [open_joint]
  change D J d (D J d (point z)) z = _
  rw [expansion J back]
  apply Finset.sum_congr rfl
  intro x _
  change K J d z x * K J d x z = _
  rw [K_symm J back d x z, sq]

include back in
theorem middle (d t : ℕ) :
    D J (2*(d+1)+t) (point z) z ≤
      ∑ x, ∑ y, K J t x y * K J d z x * K J d z y := by
  rw [show 2*(d+1)+t = d+(t+d+1)+1 by omega]
  refine (D_split J (point_nn z) d _ z).trans ?_
  have hh : D J d (D J (t+d+1) (point z)) z ≤ D J d (D J t (D J d (point z))) z := by
    exact Finset.sum_le_sum fun i _ => walk_mono J (D_split J (point_nn z) t d) d z i
  apply hh.trans
  rw [expansion J back]
  apply Finset.sum_le_sum
  intro x _
  rw [expansion J back t, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  change K J d z x * (K J t x y * K J d y z) ≤ _
  rw [K_symm J back d y z]
  exact le_of_eq (by ring)

end Virial.Certificate.Half
