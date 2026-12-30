import Virial.RandomConnectedPairRead

/-!
# Second moment for circuits exhibited by physical traversals at any return threshold
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

open Search
variable {n k t : ℕ} {p : Pairing n 3} {a : Prescription n 3} {A : ℝ}
variable {P : Law (Pairing n 3)} {j d : ℕ}
  {R : Finset (Port n × List Bool)} {S : Pairing n 3 → Finset (EdgeSet n 3)}

variable (hP : Blocks P A) (hn : 0 < n) (hA : 0 ≤ A) (hk : A*k ≤ n)
  (hb : 3*(a.length+2*j) ≤ k) (hr : ∀ i ∈ R, i.2.length = j)
  (hs : ∀ p, Fits a p → S p ⊆ circuits p j)
  (hd : ∀ p, Fits a p → coded p (known false a) d)
  (hu : ∀ p, Fits a p → displays R p a t (S p))

include hP hn hA hk hb hr hs hd hu

set_option maxHeartbeats 800000

def bill (d m t : ℕ) (u : ℝ) := (m:ℝ) * (2^d + m*u) * (2*u)^t * 2

theorem second_scan (ha : 0 < prob P a)
    (hz : 2*((j:ℝ)*(A*k/n)) ≤ 1/2) :
    refreshed P a (fun p => ((S p).card:ℝ)^2) ≤ bill d R.card t ((j:ℝ)*(A*k/n)) := by
  let u := (j:ℝ)*(A*k/n)
  let B := (2:ℝ)^d + R.card*u
  have hB : 0 ≤ B := by unfold B u; positivity
  apply le_of_mul_le_mul_left _ ha
  rw [← refresh_eq hP]
  calc
    _ ≤ restricted P a (fun p => ∑ i ∈ R, readsAt p a t i * (S p).card) := by
      refine res_mono fun p hp => ?_
      rw [sq,← sum_mul]
      exact mul_le_mul_of_nonneg_right (display_le (hu p hp)) (by positivity)
    _ ≤ ∑ _i ∈ R, B * (prob P a * (2*u)^t * 2) := by
      rw [res_sum P a R (fun i p => readsAt p a t i * (S p).card)]
      refine sum_le_sum fun i hi => ?_
      have he := hr i hi
      refine (pair_read hP hn hA hk hb hr hs hd hu i hi).trans ?_
      rw [res_mul]
      apply mul_le_mul_of_nonneg_left _ hB
      have hc := charge_mass hP hA hn hk i.2 i.1 (a := a)
        (by rw [he]; omega) (by rwa [he]) t
      rwa [he] at hc
    _ = _ := by
      rw [sum_const,nsmul_eq_mul]
      unfold B u bill
      ring

end Window
end Virial.RandomMatching.Connected
