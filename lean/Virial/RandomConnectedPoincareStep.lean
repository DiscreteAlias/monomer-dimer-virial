import Virial.RandomConnectedSwapAverage

/-!
# Control one reveal by the mean of fixed same-class swap costs
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

variable {n r m : ℕ} {P : Law (Pairing n r)} {A : ℝ}
  {s t : EdgeSet n r} {x y : Stub n r} {p q : Pairing n r}

variable {D : ℕ} {u v : Stub n r → Fin D} {w B : ℝ}

theorem avg_sum {X ι : Type} [Fintype X] (Q : Law X) (T : Finset ι) (f : ι → X → ℝ) :
    expectation Q (fun x => ∑ i ∈ T, f i x) = ∑ i ∈ T, expectation Q (f i) := by
  simp only [expectation,mul_sum]
  rw [sum_comm]

theorem one_reveal (hP : Blocks P A)
    (hw : ∀ p, P.mass p = if ∀ i, v (p i) = u i then w else 0)
    (hx : x ∉ s) (f : Pairing n r → ℝ)
    (hb : ∀ y, u y = u x → expectation P (impact f x y) ≤ B) :
    expectation P (fun p => (reveal P (insert x s) f p - reveal P s f p)^2) ≤ B := by
  let T := spare u s x
  have hT : 0 < (T.card:ℝ) := by
    have hx' : x ∈ T := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,hx⟩
    exact_mod_cast card_pos.mpr ⟨x,hx'⟩
  refine (increment hP s x f).trans ?_
  apply le_of_mul_le_mul_left _ hT
  let R (z) (p q : Pairing n r) := stepCost f x (p z) (reset p s q)
  let g (p) := ∑ z ∈ T, impact f x z p
  calc
    _ = ∑ z ∈ T, expectation P (fun p => expectation P (R z p)) := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun _ hz => change_target hw hx hz f
    _ = expectation P (fun p => expectation P (fun q => ∑ z ∈ T, R z p q)) := by
      simp_rw [avg_sum]
    _ ≤ expectation P (fun p => reveal P s g p) :=
      avg_compare fun p hp => avg_compare fun q hq => reindex_targets hw s x f hp hq
    _ = expectation P g := by
      simpa only [one_mul] using reveal_product hP s g (fun _ => 1) (fun _ _ _ => rfl)
    _ ≤ _ := by
      unfold g
      rw [avg_sum,← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun z hz => hb z (mem_filter.mp (mem_sdiff.mp hz).1).2

end Window
end Virial.RandomMatching.Connected
