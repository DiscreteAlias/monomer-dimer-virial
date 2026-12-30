import Virial.RandomConnectedExcursionTail

/-!
# Exponential moments of fresh hits with a minimum number of components
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

open Search
variable {n k t : ℕ} {p : Pairing n 3} {a : Prescription n 3} {A : ℝ}

variable {P : Law (Pairing n 3)}

def charge (t h : ℕ) : ℝ := if t ≤ h then 2^h else 0

theorem charge_nn (t h : ℕ) : 0 ≤ charge t h := by
  unfold charge
  split <;> positivity

theorem charge_series {h d : ℕ} (t : ℕ) (hd : h ≤ d) :
    charge t h ≤ ∑ i ∈ range (d+1), (2:ℝ)^(t+i) *
      (if t+i ≤ h then 1 else 0) := by
  have he (i : ℕ) (_ : i ∈ range (d+1)) :
      0 ≤ (2:ℝ)^(t+i) * (if t+i ≤ h then 1 else 0) := by split <;> positivity
  unfold charge
  split
  · next ht =>
    have hr := single_le_sum he (mem_range.mpr (by omega : h-t < d+1))
    rwa [Nat.add_sub_of_le ht,if_pos le_rfl,mul_one] at hr
  exact sum_nonneg he

theorem geom_two {x : ℝ} (hx : 0 ≤ x) (hs : x ≤ 1/2) (j : ℕ) :
    ∑ i ∈ range j, x^i ≤ 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ',pow_zero]
    simp only [pow_succ,← sum_mul]
    nlinarith only [mul_le_mul_of_nonneg_right ih hx,hs]

theorem charge_mass (hP : Blocks P A)
    (hA : 0 ≤ A) (hn : 0 < n) (hk : A*k ≤ n)
    (l : List Bool) (x : Port n) (hb : 3*(a.length+l.length) ≤ k)
    (hs : 2*((l.length:ℝ)*(A*k/n)) ≤ 1/2) (t : ℕ) :
    restricted P a (fun p => charge t (hits p a x l)) ≤
      prob P a * (2*((l.length:ℝ)*(A*k/n)))^t * 2 := by
  let ρ := (l.length:ℝ)*(A*k/n)
  have h0 := Lift.nonneg P a
  have hr : 0 ≤ ρ := by unfold ρ; positivity
  let z := fun i (p : Pairing n 3) => if t+i ≤ hits p a x l then (1:ℝ) else 0
  calc
    _ ≤ ∑ i ∈ range (l.length+1), 2^(t+i) * restricted P a (z i) := by
      simp only [restricted,expectation,mul_sum]
      conv_rhs => rw [sum_comm]
      refine sum_le_sum fun p _ => ?_
      have hp : 0 ≤ present a p := by unfold present; split <;> norm_num
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (charge_series t (hits_length p a x l)) hp) (P.nonneg p)).trans_eq ?_
      simp only [mul_sum,z]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i ∈ range (l.length+1), 2^(t+i) * (prob P a * ρ^(t+i)) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (hits_tail hP hA hn hk l x hb (t+i)) (by positivity)
    _ = prob P a * (2*ρ)^t * ∑ i ∈ range (l.length+1), (2*ρ)^i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [pow_add,mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (geom_two (by positivity) hs _) (by positivity)

end Window
end Virial.RandomMatching.Connected
