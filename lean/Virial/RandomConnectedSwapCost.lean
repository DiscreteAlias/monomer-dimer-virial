import Virial.RandomConnectedOrthogonal
import Virial.RandomConnectedEndMass

/-!
# Couple successive reveals by one physical transposition
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

variable {n r m : ℕ} {P : Law (Pairing n r)} {A : ℝ}
  {s t : EdgeSet n r} {x y : Stub n r} {p q : Pairing n r}

def reset (p : Pairing n r) (s : EdgeSet n r) (q : Pairing n r) := force (word p s) q

def stepCost (f : Pairing n r → ℝ) (x y : Stub n r) (q : Pairing n r) :=
  (f (Forcing.step q x y) - f q)^2

theorem positive_word (hp : 0 < P.mass p) (s : EdgeSet n r) :
    0 < prob P (word p s) := by
  unfold prob expectation
  refine lt_of_lt_of_le ?_ (single_le_sum (fun q _ => mul_nonneg (P.nonneg q)
    (show 0 ≤ (if Fits (word p s) q then (1:ℝ) else 0) by split <;> norm_num))
    (mem_univ p))
  rw [if_pos (word_self p s),mul_one]
  exact hp

theorem reveal_step (hP : Blocks P A) (hp : 0 < P.mass p) (s : EdgeSet n r)
    (x : Stub n r) (f : Pairing n r → ℝ) :
    reveal P (insert x s) f p =
      expectation P (fun q => f (Forcing.step (reset p s q) x (p x))) := by
  let a := (x,p x) :: word p s
  have he (q) : Fits (word p (insert x s)) q ↔ Fits a q := by
    rw [word_fits_iff]
    have hh := Search.extend_fits false x (p x) (word p s) q
    change Fits a q ↔ q x = p x ∧ Fits (word p s) q at hh
    rw [hh,word_fits_iff]
    simp
  apply mul_left_cancel₀ (positive_word hp (insert x s)).ne'
  unfold reveal refreshed
  rw [← force_condition hP]
  change _ = _ * expectation P (fun q => f (force a q))
  have hh : prob P (word p (insert x s)) = prob P a := by simp only [prob,he]
  rw [hh,← force_condition hP]
  simp only [he]

theorem increment (hP : Blocks P A) (s : EdgeSet n r) (x : Stub n r)
    (f : Pairing n r → ℝ) :
    expectation P (fun p => (reveal P (insert x s) f p - reveal P s f p)^2) ≤
      expectation P (fun p => expectation P (fun q => stepCost f x (p x) (reset p s q))) := by
  refine avg_compare fun p hp => ?_
  have he : reveal P (insert x s) f p - reveal P s f p =
      expectation P (fun q => f (Forcing.step (reset p s q) x (p x)) - f (reset p s q)) := by
    rw [reveal_step hP hp]
    simp only [reveal,refreshed,reset,expectation,mul_sub,sum_sub_distrib]
  rw [he]
  exact avg_square _ _

end Window
end Virial.RandomMatching.Connected
