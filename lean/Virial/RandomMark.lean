import Virial.RandomLogTransfer

/-! Real-valued indicators for marked subset counts. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching

def mark (P : Prop) : ℝ := if P then 1 else 0

@[simp] theorem mark_of_true {P : Prop} (h : P) : mark P = 1 := if_pos h
@[simp] theorem mark_of_false {P : Prop} (h : ¬P) : mark P = 0 := if_neg h

theorem mark_nonneg (P : Prop) : 0 ≤ mark P := by unfold mark; split <;> norm_num
theorem mark_le_one (P : Prop) : mark P ≤ 1 := by unfold mark; split <;> norm_num

theorem mark_and (P Q : Prop) : mark (P ∧ Q) = mark P * mark Q := by
  by_cases h : P <;> simp [h]

theorem mark_not (P : Prop) : mark (¬ P) = 1 - mark P := by
  by_cases h : P <;> simp [h]

theorem mark_sum {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (∑ x ∈ s, mark (P x)) = ((s.filter P).card : ℝ) := by
  have h (x : α) : mark (P x) = if P x then (1:ℝ) else 0 := by
    by_cases hx : P x <;> simp [hx]
  simp [h]

theorem mark_sum_mul {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) (g : α → ℝ) :
    (∑ a, mark (a ∈ s) * g a) = ∑ a ∈ s, g a := by
  have h (a : α) : mark (a ∈ s) = if a ∈ s then (1:ℝ) else 0 := by
    by_cases ha : a ∈ s <;> simp [ha]
  simp only [h, ite_mul, one_mul, zero_mul, ← sum_filter]
  simp

end Virial.RandomMatching
