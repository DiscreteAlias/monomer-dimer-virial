import Virial.RandomNoiseCenter

/-! Entrywise control of a growing power. Constants depend on the number
of types and the degree, not on the number of sheets. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open Matrix
variable {X : Type} [Fintype X] [DecidableEq X] {C δ : ℝ}
  {A B E F : Matrix X X ℝ}

structure Close (δ C : ℝ) (A B : Matrix X X ℝ) : Prop where
  left : ∀ i j, |A i j| ≤ C
  right : ∀ i j, |B i j| ≤ C
  diff : ∀ i j, |A i j - B i j| ≤ δ

theorem entry_le {D : ℝ} (h : ∀ i j, |A i j| ≤ C) (g : ∀ i j, |E i j| ≤ D)
    (hC : 0 ≤ C) (i j : X) : |(A*E) i j| ≤ Fintype.card X * (C*D) := by
  rw [Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hl (k : X) (_ : k ∈ univ) : |A i k * E k j| ≤ C*D := by
    rw [abs_mul]; exact mul_le_mul (h i k) (g k j) (abs_nonneg _) hC
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum hl

theorem Close.product {D η : ℝ} (h : Close δ C A B) (g : Close η D E F)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) :
    Close (Fintype.card X * (δ*D) + Fintype.card X * (C*η))
      (Fintype.card X * (C*D)) (A*E) (B*F) := by
  refine ⟨entry_le h.left g.left hC,entry_le h.right g.right hC,?_⟩
  intro i j
  have he : A*E - B*F = (A-B)*E + B*(E-F) := by rw [Matrix.sub_mul,Matrix.mul_sub]; abel
  rw [← Matrix.sub_apply,he,Matrix.add_apply]
  exact (abs_add_le _ _).trans (add_le_add
    (entry_le (A := A-B) h.diff g.left hδ _ _) (entry_le (E := E-F) h.right g.diff hC _ _))

theorem Close.power (h : Close δ C A B) (hc : 1 ≤ C) (hd : 0 ≤ δ) (k : ℕ) :
    Close (k * ((Fintype.card X:ℝ)*C)^k * δ) (((Fintype.card X:ℝ)*C)^k) (A^k) (B^k) := by
  have hp := zero_le_one.trans hc
  induction k with
  | zero =>
    constructor <;> intro i j <;> by_cases he : i = j <;> simp [Matrix.one_apply,he]
  | succ k ih =>
    rw [pow_succ' A,pow_succ' B]
    have hz := h.product ih hp hd
    refine ⟨?_,?_,?_⟩
    · intro i j; refine (hz.left i j).trans_eq ?_; rw [pow_succ']; ring
    · intro i j; refine (hz.right i j).trans_eq ?_; rw [pow_succ']; ring
    · intro i j
      refine (hz.diff i j).trans ?_
      rw [Nat.cast_add,Nat.cast_one,pow_succ']
      linarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ (Fintype.card X:ℝ)*
        ((Fintype.card X:ℝ)*C)^k * δ by positivity)]

theorem Close.trace_pair (h : Close δ C A B) (g : Close δ C E F) (hc : 1 ≤ C)
    (hd : 0 ≤ δ) (hx : (1:ℝ) ≤ Fintype.card X) (k : ℕ) :
    |((A*E)^k).trace - ((B*F)^k).trace| ≤
      Fintype.card X * (k * (((Fintype.card X:ℝ)*C)^2)^k *
        (2 * Fintype.card X * C * δ)) := by
  have hp := zero_le_one.trans hc
  have h' := h.product g hp hd
  have hl : 1 ≤ (Fintype.card X:ℝ)*(C*C) :=
    one_le_mul_of_one_le_of_one_le hx (one_le_mul_of_one_le_of_one_le hc hc)
  have hz := h'.power hl (by positivity) k
  rw [Matrix.trace,Matrix.trace,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he := sum_le_sum (s := (univ : Finset X)) (fun i _ => hz.diff i i)
  rw [sum_const,card_univ,nsmul_eq_mul] at he
  refine he.trans_eq ?_
  push_cast
  ring

end Virial.RandomMatching.Inverse.Noise
