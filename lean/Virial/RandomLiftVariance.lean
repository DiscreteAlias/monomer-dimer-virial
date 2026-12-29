import Virial.RandomLiftOverlap
import Virial.RandomLiftDisjoint

/-! Second factorial moment without independence assumptions on the
cycle counts. Apply the result at any order with small sampling cost. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift
open Estimation

variable {n r m : ℕ} {P : Law (Pairing n r)} {A : ℝ}

theorem factorial_sum (p : Pairing n r) (m : ℕ) :
    size p m * (size p m - 1) = ∑ i : Fin m, ∑ j : Fin m,
      (apart (circuits p (lengthOf i)) (circuits p (lengthOf j)) +
        (Overlap.pairs p (lengthOf i) (lengthOf j)).card) := by
  have hi (i j : Fin m) : lengthOf i = lengthOf j ↔ j = i := by
    unfold lengthOf
    constructor
    · intro h
      exact Fin.ext (by omega)
    · rintro rfl
      rfl
  have he (i j : Fin m) :
      apart (circuits p (lengthOf i)) (circuits p (lengthOf j)) +
        (Overlap.pairs p (lengthOf i) (lengthOf j)).card =
      (counts p m i:ℝ) * counts p m j - (if j = i then (counts p m i:ℝ) else 0) := by
    have h := Overlap.product p (lengthOf i) (lengthOf j)
    rw [if_congr (hi i j) rfl rfl] at h
    rw [eq_sub_iff_add_eq]
    rw [add_right_comm]
    exact h.symm
  simp only [he,sum_sub_distrib,sum_ite_eq',mem_univ,if_true,← mul_sum,← sum_mul]
  rw [mul_sub,mul_one]
  rfl

theorem second_bound (hP : Blocks P A) (hn : 0 < n) (hA : 0 ≤ A)
    (hk : 4*m ≤ n) (hsize : A * (↑(4*m) : ℝ) ≤ n)
    (hsmall : factor n (2*m) A ≤ 1/2) :
    second P m ≤ (1 + 2 * factor n (2*m) A) * first P m ^ 2 +
      (m:ℝ)^2 * jointCost n r (4*m) A := by
  have hab := hP.symmetry.image_bound hn hA hsize
  have hsize' : A * (↑(2*m) : ℝ) ≤ n :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega : 2*m ≤ 4*m)) hA).trans hsize
  have hm (i j : Fin m) := apart_mean hP (by exact_mod_cast hn) hA hsize' hsmall i j
  have ho (i j : Fin m) := overlap_bound hn hA hab hk
    (show lengthOf i + lengthOf j ≤ 4*m by have := len_le i; have := len_le j; omega)

  have hs := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ)
    (fun j _ => add_le_add (hm i j) (ho i j)))
  unfold second expectation
  simp only [factorial_sum,mul_sum]
  rw [sum_comm]
  refine le_trans ?_ (hs.trans_eq ?_)
  · refine sum_le_sum fun i _ => ?_
    rw [sum_comm]
    exact sum_le_sum fun j _ => by simp only [expectation,mul_add,sum_add_distrib,le_refl]
  · simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← mul_sum,← sum_mul,first,sq]
    ring

end Virial.RandomMatching.Inverse.Lift
