import Virial.RandomNoiseExposure
import Virial.RandomNoiseTrace

/-! Row sums and reversibility of the empirical turn counts. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {n r d : ℕ} (u : Stub n r → Fin d)

theorem total_pop : ∑ i, pop u i = (n:ℝ)*r := by
  have h (i) : pop u i = ∑ x, if u x = i then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl
  simp_rw [h]
  rw [sum_comm]
  simp [Stub]

theorem incidence_sum (i j : Fin d) :
    incidence u i j = ∑ x : Turn n r, if u (enter x) = i ∧ u (leave x) = j then (1:ℝ) else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem reflect (i j : Fin d) : incidence u i j = incidence u j i := by
  rw [incidence_sum,incidence_sum,← Equiv.sum_comp (flipping n r)]
  refine sum_congr rfl fun x _ => ?_
  change (if u (leave x) = i ∧ u (enter x) = j then (1:ℝ) else 0) = _
  simp only [and_comm]

theorem table_value (i j : Fin d) : table u i j = incidence u i j / pop u i := by
  rw [table,Matrix.mul_apply,incidence_sum,Finset.sum_div]
  refine sum_congr rfl fun x _ => ?_
  by_cases hi : u (enter x) = i <;> by_cases hj : u (leave x) = j <;>
    simp [dest,source,hi,hj,one_div,show (i = u (enter x)) ↔ u (enter x) = i from eq_comm]

def extra (r : ℕ) := (r:ℝ)-1

theorem row_sum (hr : 3 ≤ r) (i : Fin d) :
    ∑ j, incidence u i j = extra r * pop u i := by
  let e : Turn n r ≃ Σ x : Stub n r, {z : Fin r // x.2 ≠ z} :=
    ⟨fun t => ⟨enter t,t.2.val.2,t.2.property⟩,
      fun t => (t.1.1,⟨(t.1.2,t.2.val),t.2.property⟩),fun _ => rfl,fun _ => rfl⟩
  have h (x : Stub n r) : (Fintype.card {z : Fin r // x.2 ≠ z}:ℝ) = extra r := by
    rw [Fintype.card_subtype,show univ.filter (fun z : Fin r => x.2 ≠ z) = univ.erase x.2 by
      ext; simp [ne_comm],card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,extra]
  simp_rw [incidence_sum]
  rw [sum_comm,← Equiv.sum_comp e.symm,Fintype.sum_sigma]
  have h₁ (x : Stub n r) (z : {z : Fin r // x.2 ≠ z}) :
      (∑ j, if u (enter (e.symm ⟨x,z⟩)) = i ∧ u (leave (e.symm ⟨x,z⟩)) = j
        then (1:ℝ) else 0) = if u x = i then 1 else 0 := by
    by_cases hx : u x = i <;> simp [e,enter,hx]
  simp only [h₁,sum_const,card_univ,nsmul_eq_mul,h,← mul_sum]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem incidence_bounds (hr : 3 ≤ r) (i j : Fin d) :
    0 ≤ incidence u i j ∧ incidence u i j ≤ extra r * pop u i := by
  refine ⟨Nat.cast_nonneg _,?_⟩
  rw [← row_sum u hr]
  exact single_le_sum (f := incidence u i) (fun _ _ => Nat.cast_nonneg _) (mem_univ _)

end Virial.RandomMatching.Inverse.Noise
