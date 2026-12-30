import Virial.RandomConnectedPoolAction

/-!
# The centered ideal class walk for every depth and both starting sides
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

variable (G : Layout) (i : Label)

def idealWalk : ℕ → Bool → Label → ℝ
  | 0, _ => initial i
  | j+1, s => idealStep G (!s) (idealWalk j (!s))

theorem start_stats : baseMean (initial i) = 0 ∧ diff (initial i) = diff (atom i) := by
  have he : keptMean (initial i) = keptMean (atom i) - pi0 i := by
    simp [keptMean,initial,E,sum_sub_distrib]
    <;> ring
  constructor
  · rw [baseMean,he,initial,pi0,baseMean]
    ring
  funext e
  rw [diff,he,initial,diff]
  ring

theorem branch_scale (s : Bool) (f : E → ℝ) (c : ℝ) (e : E) :
    branch G s (fun i => c*f i) e = c * branch G s f e := by
  simp [branch,gather,liftRow,← mul_sum,mul_sub]

theorem mean_step (s : Bool) (f : Label → ℝ) (hf : baseMean f = 0) :
    baseMean (idealStep G s f) = 0 ∧
    diff (idealStep G s f) = fun e => retention/2 * branch G s (diff f) e := by
  have hu : keptMean (idealStep G s f) = 0 := by
    simp only [keptMean,idealStep,hf,zero_add,pack_edge,← mul_sum,branch_total,sum_diff,
      mul_zero,zero_div]
  constructor
  · rw [baseMean,hu,(ideal_rows G s f).1,hf,mul_zero,mul_zero,add_zero]
  funext e
  rw [diff,hu,sub_zero,idealStep,pack_edge,hf,zero_add]

theorem ideal_decomposition (j : ℕ) (s : Bool) :
    baseMean (idealWalk G i j s) = 0 ∧
    diff (idealWalk G i j s) =
      fun e => (retention/2)^j * iterate G (diff (atom i)) j (!s) e := by
  induction j generalizing s with
  | zero => simpa [idealWalk,iterate] using start_stats i
  | succ j ih =>
    obtain ⟨hh,he⟩ := ih (!s)
    rw [idealWalk]
    obtain ⟨hz,hd⟩ := mean_step G (!s) _ hh
    refine ⟨hz,?_⟩
    rw [hd,he]
    funext e
    rw [branch_scale,iterate,pow_succ]
    ring

theorem ideal_exact (j : ℕ) (s : Bool) :
    idealWalk G i (j+1) s = pack 0
      (fun e => (retention/2)^(j+1) * iterate G (diff (atom i)) (j+1) (!s) e) := by
  obtain ⟨hh,he⟩ := ideal_decomposition G i j (!s)
  rw [idealWalk]
  funext c
  rw [idealStep,hh,zero_add,he]
  apply congrArg (fun f => pack 0 f c)
  funext e
  rw [branch_scale,iterate,pow_succ]
  ring

theorem ideal_decay (h : Bool) (j : ℕ) (s : Bool) (c : Label) :
    |idealWalk (witness h) i j s c| ≤ 42 * decay^j := by
  have ht := growth_bounds.1
  cases j with
  | zero =>
    rw [idealWalk,pow_zero,mul_one]
    exact (start_small i c).trans (by norm_num)
  | succ j =>
    rw [ideal_exact]
    refine Fin.cases ?_ (fun e => ?_) c
    · rw [pack_zero,abs_zero]; positivity
    have hr : 0 ≤ (retention/2)^(j+1) := by unfold retention; positivity
    rw [pack_edge,abs_mul,abs_of_nonneg hr]
    refine (mul_le_mul_of_nonneg_left
      (witness_clean h (sum_diff (atom i)) (seed_small i) (j+1) (!s) e) hr).trans_eq ?_
    rw [show decay = retention/2*beta from by unfold decay; ring,mul_pow]
    ring

end Window
end Virial.RandomMatching.Connected
