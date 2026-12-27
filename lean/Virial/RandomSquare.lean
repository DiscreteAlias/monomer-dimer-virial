import Virial.RandomPairMoment
import Virial.RandomSwitch

/-!
# Square bound for uniform simple regular bipartite graphs

All levels through j=n are controlled with the same constant.
The remaining logarithmic first moment is separate.
-/

noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching

/-- Explicit finite-size bound on the uniform simple ensemble.
The factor j in the second moment is linear even at the endpoint. -/
theorem simple_coord_second {r n j : ℕ} (hr : 3 ≤ r) (hn : 4*r ≤ n)
    (hj : 1 ≤ j) (hjn : j ≤ n) :
    (∑ A ∈ graphs n r, (coord n (r-1) (normalized r A) j)^2) ≤
      (graphs n r).card * (4 * Real.exp (4 + 2*(r:ℝ)^2) * j *
        (2 * Real.sqrt ((r:ℝ)-1) / (r:ℝ))^(2*j)) := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hq : 2 ≤ q := by omega
  let ρ := 2 * Real.sqrt q / ((q:ℝ)+1)
  let x := 2 * Real.exp 2 * Real.sqrt j * ρ^j
  have hp : (∑ p : Pairing n (q+1), (coord n q (pairRatio p) j)^2) ≤
      (Fintype.card (Pairing n (q+1)):ℝ) * x^2 := by
    rw [pairing_coord_second hq hj hjn]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ (shifted_amplitude_le hq hj hjn) 2)
      (by positivity)
    have := shiftedSum_nonneg hq hj hjn
    positivity
  have hb := mean_transfer (Real.exp_pos _)
    (PairSwitch.simplicity_exp_bound (by omega) hn)
    (fun A => (coord n q (normalized (q+1) A) j)^2)
    (fun p => (coord n q (pairRatio p) j)^2)
    (fun p hs => by rw [show pairRatio p = normalized (q+1) (pairGraph p)
        from funext (pairRatio_simple hs)])
    (fun _ => sq_nonneg _) (sq_nonneg x) hp
  simp only [Nat.succ_sub_one, Nat.cast_succ, add_sub_cancel_right] at hb ⊢
  refine hb.trans_eq ?_
  unfold x ρ
  rw [Real.exp_neg, div_inv_eq_mul, Real.exp_add, show Real.exp 4 = Real.exp 2 ^ 2 by
    rw [sq, ← Real.exp_add]; norm_num]
  rw [Nat.mul_comm 2 j, pow_mul]
  simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg j)]
  ring

/-- The square estimate requires only the degree restriction. -/
theorem squareBound {r : ℕ} (hr : 3 ≤ r) : SquareBound r := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hq : 2 ≤ q := by omega
  refine squareBound_of_pairing (simplicity_floor (by omega)) (fun _ => pairRatio)
    (fun _ _ hp i _ => pairRatio_simple hp i) (K := 2 * Real.exp 2) (by positivity) ?_
  refine Eventually.of_forall fun n j hj hjn => ?_
  simp only [Nat.succ_sub_one, Nat.cast_succ, add_sub_cancel_right]
  exact pairing_coord_decay hq hj hjn

theorem levelMoments {r : ℕ} (hr : 3 ≤ r) : LevelMoments r :=
  (levelMoments_iff hr).mpr (squareBound hr)

theorem countsBound {r : ℕ} (hr : 3 ≤ r) : CountsBound r (51/50) :=
  counts_of_levels hr (levelMoments hr)

/-- It suffices to prove fixed-index absolute moment estimates for the logarithm. -/
theorem federbush_of_logMoments {r : ℕ} (hr : 3 ≤ r) (hl : LogMoments r (51/50)) :
    Tendsto (fun n => fraction n r (fun A => BothPositive n r (matchingCount A)))
      atTop (𝓝 1) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n => fraction n r (fun A => BothClose n r ε (matchingCount A))) atTop (𝓝 1) :=
  federbush_of_estimates hr (squareBound hr) hl

end Virial.RandomMatching
