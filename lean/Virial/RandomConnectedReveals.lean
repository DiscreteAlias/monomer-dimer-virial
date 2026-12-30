import Virial.RandomConnectedPorts
import Virial.RandomConnectedGenerator

/-!
# Orthogonal increments from revealing a fixed set of sources
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

variable {n r m : ℕ} {P : Law (Pairing n r)} {A : ℝ}
  {s t : EdgeSet n r} {x y : Stub n r} {p q : Pairing n r}

def reveal (P : Law (Pairing n r)) (s : EdgeSet n r) (f : Pairing n r → ℝ) (p : Pairing n r) :=
  refreshed P (word p s) f

theorem reveal_product (hP : Blocks P A) (s : EdgeSet n r) (f g : Pairing n r → ℝ)
    (hg : ∀ p q : Pairing n r, Fits (word p s) q → g q = g p) :
    expectation P (fun p => g p * reveal P s f p) = expectation P (fun p => g p * f p) := by
  let R (p : Pairing n r) := word p s
  let B := univ.image R
  have hf (a) (ha : a ∈ B) (q : Pairing n r) : Fits a q ↔ R q = a := by
    obtain ⟨p,_,rfl⟩ := mem_image.mp ha
    exact ⟨fun h => (word_eq_of_fits h).symm,fun h => by rw [← h]; exact word_self _ _⟩
  have parts (u : Pairing n r → ℝ) : expectation P u =
      ∑ a ∈ B, expectation P (fun q => if Fits a q then u q else 0) := by
    unfold expectation
    rw [sum_comm (s := B)]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_eq_single_of_mem (R q) (mem_image_of_mem _ (mem_univ q))]
    · simp only [if_pos (show Fits (R q) q from word_self _ _)]
    · intro a ha hne
      simp only [if_neg (fun h => hne ((hf a ha q).mp h).symm),mul_zero]
  rw [parts,parts (fun p => g p * f p)]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨p,_,rfl⟩ := mem_image.mp ha
  have hp (q) : (if Fits (R p) q then g q * reveal P s f q else 0) =
      (if Fits (R p) q then (1:ℝ) else 0) * (g p * refreshed P (R p) f) := by
    split
    · next h => rw [hg _ _ h,reveal,← word_eq_of_fits h,one_mul]; rfl
    simp
  have hq (q) : (if Fits (R p) q then g q * f q else 0) =
      g p * (if Fits (R p) q then f q else 0) := by
    split
    · next h => rw [hg _ _ h]
    simp
  simp_rw [hp,hq]
  calc
    _ = prob P (R p) * (g p * refreshed P (R p) f) := by
      simp only [prob,expectation,sum_mul,mul_assoc]
    _ = g p * expectation P (fun q => if Fits (R p) q then f q else 0) := by
      rw [force_condition hP]
      unfold refreshed
      ring
    _ = _ := by
      simp only [expectation,mul_sum]
      exact sum_congr rfl fun _ _ => by ring

end Window
end Virial.RandomMatching.Connected
