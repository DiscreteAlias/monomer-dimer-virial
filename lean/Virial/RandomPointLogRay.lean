import Virial.RandomPointLogSign

/-!
# Solving the pointed recurrence at one circuit length

Shifting the signed convolution by d changes its sign except at
the new initial coefficient. This cancels the term that counts
reusing the distinguished circuit.
-/

noncomputable section
open Finset
namespace Virial.RandomMatching.PointLog

variable {d j : ℕ} {C D : ℕ → ℝ} {a : ℕ → ℕ → ℝ}

def raySum (C D : ℕ → ℝ) (d k : ℕ) : ℝ :=
  ∑ i ∈ range (k+1), sign d i * C d * D (k-i)

theorem ray_step (C D : ℕ → ℝ) (hd : 0 < d) (t : ℕ) :
    raySum C D d (d+t) = C d * D t - raySum C D d t := by
  have hz : (∑ i ∈ range d, sign d i * C d * D (d+t-i)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [sign_small (mem_range.mp hi), zero_mul, zero_mul]
  rw [raySum, Nat.add_assoc d t 1, sum_range_add, hz, zero_add]
  calc
    _ = ∑ i ∈ range (t+1),
        ((if i = 0 then C d * D t else 0) - sign d i * C d * D (t-i)) := by
      refine sum_congr rfl fun i _ => ?_
      rw [sign_step hd, show d+t-(d+i) = t-i by omega]
      by_cases hi : i = 0
      · subst i
        simp
      · rw [if_neg hi, if_neg hi]
        ring
    _ = _ := by rw [sum_sub_distrib]; simp [raySum]

theorem ray_identity (hd : 0 < d)
    (ha : ∀ t, d+t ≤ j → C d * D t =
      a d t + if d ≤ t then a d (t-d) else 0)
    (k : ℕ) (hk : k ≤ j) :
    raySum C D d k = if d ≤ k then a d (k-d) else 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hdk : d ≤ k
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hdk
      rw [ray_step C D hd, ha t hk, ih t (by omega) (by omega), if_pos hdk,
        Nat.add_sub_cancel_left, add_sub_cancel_right]
    · rw [if_neg hdk]
      refine sum_eq_zero fun i hi => ?_
      have := mem_range.mp hi
      rw [sign_small (by omega : i < d), zero_mul, zero_mul]

theorem ray_positive (hd : 0 < d)
    (ha : ∀ t, d+t ≤ j → C d * D t =
      a d t + if d ≤ t then a d (t-d) else 0)
    {k : ℕ} (hdk : d ≤ k) (hk : k ≤ j) :
    (∑ i ∈ range k, sign d (i+1) * C d * D (k-(i+1))) = a d (k-d) := by
  have h := ray_identity hd ha k hk
  rw [raySum, sum_range_succ', sign_zero, zero_mul, zero_mul, add_zero, if_pos hdk] at h
  exact h

end Virial.RandomMatching.PointLog
