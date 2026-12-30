import Virial.RandomConnectedPanel
import Virial.RandomConnectedIrregular

/-!
# The regular signed jump from the deterministic single-component identities
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

open Search
variable {n k m : ℕ} {p w : Pairing n 3} {s U : EdgeSet n 3} {P : Law (Pairing n 3)}
  {A : ℝ} {i j : Fin m}

variable {l : ℕ} {B : Mask n 67} {h : Bool} {δ c w₀ C : ℝ}
  (hg : Accurate B h δ) (hd : δ+l*(67*(δ*42)) ≤ decay^l)
  (hn : 0 < n) (hc : growth^l ≤ n)
  (hw : ∀ p, P.mass p = if ∀ i, B.right (p i) = B.left i then w₀ else 0)
  (hl : Noise.large B.right 200)
  (hz : (200:ℝ)*k ≤ (n:ℝ)) (hf : k*((200:ℝ)/n*k) ≤ (1:ℝ)/2)
  (hu : cycleScale n j ≤ n) (ht : 2*((lengthOf j:ℝ)*(200*k/n)) ≤ 1/2)

def regularCost (k j : ℕ) (C : ℝ) := 2*(C+manyCost 200 k j)

def BothSides (B : Mask n 67) (w : Pairing n 3) (s : EdgeSet n 3) (l k : ℕ)
    (i j : Fin m) (C : ℝ) (p : Pairing n 3) :=
  Single B (recordPairs w s p) (queried w s p) l k j (oldCenter (lengthOf i) (cycleScale n j)) C ∧
  Single B (rewiredPairs w s p) (queried w s p) l k j
    (newCenter (lengthOf i) (min (lengthOf i) (lengthOf j)-1) (cycleScale n j) +
      if j = i then 1 else 0) C

include hg hd hn hc hw hl hz hf hu ht

theorem regular_word (hb : 3*(U.card+2*lengthOf j) ≤ k) (ha : 0 < prob P (word p U))
    (hr : coded p U 1) (hs : Single B (word p U) U l k j c C) :
    ReadingBound P (word p U) U j c (regularCost k (lengthOf j) C*cycleScale n j) := by
  have hP : Blocks P 200 := ⟨67,_,_,_,hl,hw⟩
  have h1 := single_bound hg hd hn hc hw hl hz hf ha hs
  have h2 := regular_many hP hn (by norm_num) hz hb ht ha hr hu
  apply ReadingBound.of_square hP ha
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (add_le_add h1 h2)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by unfold regularCost; ring))
  unfold squareCost refreshed expectation
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun q _ => ?_
  rw [← mul_add,mul_left_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (P.nonneg q)
  have he (x y : ℝ) : (x-c)^2 ≤ 2*((x-y-c)^2 + y^2) := by
    nlinarith only [sq_nonneg (x-c-2*y)]
  exact he _ _

theorem regular_local (hb : 3*(2*s.card+2*lengthOf j) ≤ k)
    (hp : 0 < P.mass p) (hs : Circuit w s) (ha : 0 < prob P (word w s))
    (hr : defects s (s.image w) p = 0) (he : BothSides B w s l k i j C p)
    (hg₀ : cycleScale n j ≤ ((2:ℝ)^(min (lengthOf i) (lengthOf j)-1))^2) :
    refreshed P (recordPairs w s p) (fun q => jump i j (word w s) q ^ 2) ≤
      (12*regularCost k (lengthOf j) C + 4*(lengthOf i:ℝ)^2)*cycleScale n j := by
  have hP : Blocks P 200 := ⟨67,_,_,_,hl,hw⟩
  have ht' := query_card w p s
  have hq : 3*((queried w s p).card+2*lengthOf j) ≤ k := by omega
  have h1 := prob_record_pos hp w s
  have h2 : 0 < prob P (rewiredPairs w s p) := by rw [← transport_probability hP hp ha]; exact h1
  have ho := old_rank w p s
  have hn' := new_rank p hs
  rw [hr] at ho hn'
  have hx := regular_word hg hd hn hc hw hl hz hf hu ht hq (p := p) h1
    (coded_mono ho (by omega)) he.1
  have hy := regular_word hg hd hn hc hw hl hz hf hu ht hq (p := force (word w s) p) h2
    hn' he.2
  let c := oldCenter (lengthOf i) (cycleScale n j)
  refine (local_second hP hp ha i j c).trans ?_
  have h₀ := hx.square (d := c) hP h1
  have h₁ := hy.square (d := c + if j = i then 1 else 0) hP h2
  rw [add_sub_add_right_eq_sub] at h₁
  dsimp only [c,recordPairs,rewiredPairs] at h₀ h₁ ⊢
  rw [sub_self] at h₀
  linarith only [h₀,h₁,gap_bound (i := lengthOf i) (by unfold cycleScale; positivity) hg₀]

end Window
end Virial.RandomMatching.Connected
