import Virial.RandomLogCycles

/-!
# Signed divisor sums for the logarithm of one circuit factor
-/

noncomputable section
open Finset
namespace Virial.RandomMatching.PointLog

variable {d k : ℕ}

/-- Alternating weights on the positive multiples of d. -/
def sign (d k : ℕ) : ℝ := if 0 < k ∧ d ∣ k then (-1 : ℝ)^(k/d+1) else 0

@[simp] theorem sign_zero (d : ℕ) : sign d 0 = 0 := by simp [sign]

theorem sign_self (hd : 0 < d) : sign d d = 1 := by
  norm_num [sign, hd, Nat.div_self hd]

theorem sign_small (h : k < d) : sign d k = 0 := by
  exact if_neg fun hh => h.not_ge (Nat.le_of_dvd hh.1 hh.2)

theorem sign_step (hd : 0 < d) (k : ℕ) :
    sign d (d+k) = (if k = 0 then 1 else 0) - sign d k := by
  by_cases hk : k = 0
  · subst k
    simp [sign_self hd]
  have he : d ∣ d+k ↔ d ∣ k := (Nat.dvd_add_iff_right (dvd_refl d)).symm
  have hp : 0 < k := Nat.pos_of_ne_zero hk
  have hp' : 0 < d+k := by omega
  by_cases h : d ∣ k
  · rw [sign, sign, if_pos ⟨hp',he.mpr h⟩, if_neg hk, if_pos ⟨hp,h⟩,
      Nat.add_div_left k hd, pow_succ _ (k/d+1)]
    ring
  · simp [sign, he, h, hk]

private theorem proper (h : d < k) (hd : d ∣ k) : d ≤ k/2 := by
  obtain ⟨a, ha⟩ := hd
  have h₂ : 2 ≤ a := by
    by_contra hn
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> simp_all
  have h₃ := Nat.mul_le_mul_left d h₂
  omega

private theorem term (C : ℕ → ℝ) (hk : 0 < k) (d : ℕ) :
    (k : ℝ) * (cycleSign k d * C d) = (d : ℝ) * (sign d k * C d) := by
  have hk' : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  by_cases hd : 0 < d
  · by_cases h : d ∣ k
    · rw [cycleSign, if_pos ⟨hd,h⟩, sign, if_pos ⟨hk,h⟩]
      field_simp
    · simp [cycleSign, sign, h]
  · have : d = 0 := by omega
    simp [this, cycleSign]

theorem weight (C : ℕ → ℝ) (k : ℕ) :
    (k : ℝ) * cycleLog C (fun _ => 0) k =
      ∑ d ∈ range (k+1), (d : ℝ) * (sign d k * C d) := by
  by_cases hk : 0 < k
  · have hp : k/2+1 ≤ k := by omega
    rw [cycleLog, sub_zero, mul_add, mul_sum, sum_range_succ
      (fun d => (d : ℝ) * (sign d k * C d)) k, sign_self hk, one_mul, add_comm]
    congr 1
    simp only [term C hk]
    refine sum_subset (range_mono hp) ?_
    intro d hd hn
    have h : ¬ d ∣ k := by
      intro he
      exact hn (mem_range_succ_iff.mpr (proper (mem_range.mp hd) he))
    simp [sign, h]
  · have : k = 0 := by omega
    simp [this]

theorem weight_pad (C : ℕ → ℝ) {m : ℕ} (h : k ≤ m) :
    (k : ℝ) * cycleLog C (fun _ => 0) k =
      ∑ d ∈ range (m+1), (d : ℝ) * (sign d k * C d) := by
  rw [weight]
  refine sum_subset (range_mono (Nat.succ_le_succ h)) ?_
  intro d _ hd
  rw [sign_small (show k < d by rw [mem_range] at hd; omega), zero_mul, mul_zero]

end Virial.RandomMatching.PointLog
