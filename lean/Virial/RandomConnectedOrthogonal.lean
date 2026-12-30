import Virial.RandomConnectedReveals

/-!
# Squared reveal increments telescope without conditional independence
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

variable {n r m : ℕ} {P : Law (Pairing n r)} {A : ℝ}
  {s t : EdgeSet n r} {x y : Stub n r} {p q : Pairing n r}

theorem reveal_sq (hP : Blocks P A) (hst : s ⊆ t) (f : Pairing n r → ℝ) :
    expectation P (fun p => (reveal P t f p)^2) =
      expectation P (fun p => (reveal P s f p)^2) +
        expectation P (fun p => (reveal P t f p - reveal P s f p)^2) := by
  have h (w : EdgeSet n r) (hs : s ⊆ w) :
      expectation P (fun p => reveal P s f p * reveal P w f p) =
        expectation P (fun p => reveal P s f p * f p) := by
    refine reveal_product hP w f _ fun p q hp => ?_
    rw [reveal,reveal,word_eq_of_fits (anchor_of_subset hs p q hp)]
  have he := (h t hst).trans (h s (Subset.refl _)).symm
  calc
    _ = expectation P (fun p => (reveal P s f p)^2) +
        expectation P (fun p => (reveal P t f p - reveal P s f p)^2) +
        2 * (expectation P (fun p => reveal P s f p * reveal P t f p) -
             expectation P (fun p => reveal P s f p * reveal P s f p)) := by
      simp only [expectation,← sum_add_distrib,← sum_sub_distrib,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [he]; ring

theorem avg_const {X : Type} [Fintype X] (Q : Law X) (c : ℝ) :
    expectation Q (fun _ => c) = c := by rw [expectation,← sum_mul,Lift.total,one_mul]

theorem avg_linear {X : Type} [Fintype X] (Q : Law X) (g f : X → ℝ) (c : ℝ) :
    expectation Q (fun x => c * g x + f x) = c * expectation Q g + expectation Q f := by
  simp only [expectation,mul_add,sum_add_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem avg_square {X : Type} [Fintype X] (Q : Law X) (g : X → ℝ) :
    (expectation Q g)^2 ≤ expectation Q (fun x => (g x)^2) := by
  let c := expectation Q g
  have hw : 0 ≤ expectation Q (fun x => (g x-c)^2) :=
    sum_nonneg fun x _ => mul_nonneg (Q.nonneg x) (sq_nonneg _)
  have he : expectation Q (fun x => (g x-c)^2) =
      expectation Q (fun x => (g x)^2) + expectation Q (fun _ => c^2) -
      2*c*expectation Q g := by
    simp only [expectation,← sum_add_distrib,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he,avg_const] at hw
  unfold c at hw
  linarith

theorem avg_compare {X : Type} [Fintype X] {Q : Law X} {g f : X → ℝ}
    (h : ∀ p, 0 < Q.mass p → g p ≤ f p) :
    expectation Q g ≤ expectation Q f := by
  refine sum_le_sum fun p _ => ?_
  rcases (Q.nonneg p).eq_or_lt with hz|hp
  · rw [← hz,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h p hp) hp.le

end Window
end Virial.RandomMatching.Connected
