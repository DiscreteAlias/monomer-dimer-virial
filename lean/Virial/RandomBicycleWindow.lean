import Virial.RandomBicycleCollision
import Virial.RandomBicycleNoise

/-!
# Uniform collision estimate through the full two-copy window
-/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Bicycle
open Inverse Inverse.Estimation Inverse.Lift Inverse.Bass Stein Forcing

theorem window_small : ∀ᶠ N in atTop,
    2*(2*order N) < N ∧ 196*((2*order N : ℕ):ℝ)^2 ≤ N := by
  have h := (poly_decay 2).comp order_grows
  filter_upwards [eventually_gt_atTop 0,h.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/3136))] with N hn he
  let t := order N
  have ht : (t:ℝ)^2*(49/50:ℝ)^t < 1/3136 := he
  have hm : (t:ℝ)^2 / 4^t < 1/3136 := by
    rw [div_eq_mul_inv,← inv_pow]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (sq_nonneg _)) ht
  have hw : (4:ℝ)^t ≤ 4*N := (order_window hn).1
  have hbound : 196*((2*t : ℕ):ℝ)^2 ≤ N := by
    rw [div_lt_iff₀ (by positivity)] at hm
    push_cast
    linarith only [hm,hw]
  have hnat : 196*(2*t)^2 ≤ N := by exact_mod_cast hbound
  have hp : 0 < t := by unfold t order; omega
  exact ⟨by change 2*(2*t) < N; nlinarith, hbound⟩

theorem window_collision (F : Base 9) (hF : F.order = 48) :
    ∀ᶠ N in atTop, ∀ q : Pairing (sheets N) 9, ∀ G R : EdgeSet (sheets N) 9,
      Disjoint G R → (G ∪ R).card ≤ 2 * order N →
      let P := canonical F (by decide) (sheets N)
      |(expectation P fun p => if Fits (word q G) p then
        (50:ℝ)^(2*R.card - (forced p q R).card) else 0) - Inverse.Lift.weight P q G| ≤
        196*((2*order N : ℕ):ℝ)^2/N * Inverse.Lift.weight P q G := by
  filter_upwards [window_small] with N hn
  intro q G R hd hk
  have hf : admissible F (sheets N) := ⟨N,by rw [sheets,hF]; omega⟩
  obtain ⟨L,b,u,v,hp,⟨B⟩⟩ := canonical_lift (by decide : 3 ≤ 9) hf
  have he : 2 * sheets N = F.order*L := by
    simpa [Inverse.Lift.Row,two_mul] using Fintype.card_congr B.chart
  rw [sheets,hF] at he
  have hL : L = N := by omega
  subst L
  exact collision_error hp q hd hk hn.1 hn.2

end Virial.RandomMatching.Bicycle
