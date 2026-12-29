import Virial.RandomBicycleTail
import Virial.RandomBicycleTableVariance

/-! Explicit polynomial constants for the three unsigned table bounds. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Bicycle.Explore
open Inverse.Lift Inverse.Estimation Inverse.Bass

variable {b t N : ℕ} {u v : Stub (sheets N) → Fin b}
    {P : Law (Pairing (sheets N) 9)}

theorem window_reward : ∀ᶠ N in atTop, ∀ k ≤ 2 * order N, (4096:ℝ) ≤ reward k N := by
  have h := (shifted_decay 4).comp order_grows
  filter_upwards [eventually_gt_atTop 0,h.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/68719476736))] with N hn he
  intro k hk
  let t := order N
  have ht : ((t:ℝ)+1)^4*(49/50:ℝ)^t < 1/68719476736 := he
  have hm : ((t:ℝ)+1)^4 / 4^t < 1/68719476736 := by
    rw [div_eq_mul_inv,← inv_pow]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)) ht
  have hw : (4:ℝ)^t ≤ 4*N := (order_window hn).1
  have hk' : (k:ℝ) ≤ 2*t := by exact_mod_cast hk
  have hl := pow_le_pow_left₀ (show (0:ℝ) ≤ k+1 by positivity)
    (show (k:ℝ)+1 ≤ 2*(t+1:ℝ) by linarith) 4
  rw [div_lt_iff₀ (by positivity)] at hm
  rw [reward_eq,denom,le_div_iff₀ (by positivity)]
  linarith only [hw,hl,hm]

theorem unsigned_tables (hu : Uniform P u v N) (hn : 0 < N)
    (h : ∀ k ≤ 2*t, (4096:ℝ) ≤ reward k N) :
    baseTotal N u v t ≤ budget 1 t * (8:ℝ)^t / N ∧
    bothTotal N u v t critical ≤ budget 2 (2*t) * (8:ℝ)^(2*t) / (N:ℝ)^2 ∧
    bothTotal N u v t high ≤ budget 3 (2*t) * (8:ℝ)^(2*t) / (N:ℝ)^3 := by
  refine ⟨base_le_strips.trans ?_,critical_le_strips.trans
    (tail hu hn (by decide) (h _ le_rfl)),high_le_strips.trans
    (tail hu hn (by decide) (h _ le_rfl))⟩
  simpa only [pow_one] using tail hu hn (by decide : 0 < 1) (h t (by omega))

end Virial.RandomMatching.Bicycle.Explore
