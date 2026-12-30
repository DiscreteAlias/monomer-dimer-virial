import Virial.RandomConnectedPorts

/-!
# Close the delayed comparison on dyadic shells without a small offset constant
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window


variable {A E : ℝ} {d : ℕ → ℝ} {N : ℕ}

def shell (d : ℕ → ℝ) (j : ℕ) := if j < 2 then (2:ℝ) else d (j-2)

theorem shell_cost (hd : ∀ j, 0 ≤ d j) (n : ℕ) :
    (∑ j ∈ range (n+1), shell d j) ≤ 4 + ∑ j ∈ range n, d j := by
  cases n with
  | zero => norm_num [shell]
  | succ n =>
    rw [sum_range_succ',sum_range_succ']
    have he : (∑ i ∈ range n, shell d (i+1+1)) = ∑ i ∈ range n, d i := by
      refine sum_congr rfl fun i _ => ?_
      simp [shell]
    rw [he,sum_range_succ]
    norm_num [shell]
    linarith [hd n]

theorem geometric_shells (hA : 0 ≤ A) (hE : 0 ≤ E)
    (h : ∀ j ≤ N, d j ≤ E + A*(∑ i ∈ range j, d i)) :
    d N ≤ E*Real.exp (A*N) := by
  let z (j : ℕ) := E + A * ∑ i ∈ range j, d i
  have hu (j : ℕ) (hj : j ≤ N) : z j ≤ E*Real.exp (A*j) := by
    induction j with
    | zero => simp [z]
    | succ j ih =>
      have he : z (j+1) = z j + A*d j := by unfold z; rw [sum_range_succ]; ring
      have hh : d j ≤ z j := h j (by omega)
      rw [he]
      calc
        _ ≤ z j * (A+1) := by nlinarith
        _ ≤ E*Real.exp (A*j)*Real.exp A :=
          mul_le_mul (ih (by omega)) (Real.add_one_le_exp A) (by positivity) (by positivity)
        _ = _ := by rw [mul_assoc,← Real.exp_add,Nat.cast_succ,mul_add,mul_one]
  exact (h N le_rfl).trans (hu N le_rfl)

theorem delayed (hA : 0 ≤ A) (hE : 0 ≤ E) (hd : ∀ j, 0 ≤ d j)
    (h : ∀ j ≤ N, d j ≤ E + A * (2 + ∑ i ∈ range (j+1), shell d i)) :
    d N ≤ (E+6*A)*Real.exp (A*N) := by
  refine geometric_shells hA (by positivity) fun j hj => (h j hj).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (shell_cost hd j) hA]

end Window
end Virial.RandomMatching.Connected
