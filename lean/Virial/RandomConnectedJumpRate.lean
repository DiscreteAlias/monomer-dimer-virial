import Virial.RandomConnectedRegular
import Virial.RandomConnectedOrthogonal

/-!
# Joint rate for actual planted cycle jumps assuming only the regular path dissections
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

def coeff (k I J : ℕ) (C : ℝ) :=
  max (12*regularCost k J C + 4*(I:ℝ)^2) (4*irregularCost 200 k J)

include hg hd hn hc hw hl hz hf hu ht

theorem jump_rate (hb : 3*(2*s.card+2*lengthOf j) ≤ k)
    (hs : Circuit w s) (ha : 0 < prob P (word w s))
    (he : ∀ p, 0 < P.mass p → defects s (s.image w) p = 0 → BothSides B w s l k i j C p)
    (hsmall : 30 * k * hitRate n 3 k 200 ≤ 1)
    (hl₀ : 1 ≤ n*cycleScale n j)
    (hg₀ : cycleScale n j ≤ ((2:ℝ)^(min (lengthOf i) (lengthOf j)-1))^2) :
    expectation P (fun q => jump i j (word w s) q ^ 2) ≤
      coeff k (lengthOf i) (lengthOf j) C *
        (1+240*k*(200*(((k+k)*3:ℕ):ℝ))) * cycleScale n j := by
  have hP : Blocks P 200 := ⟨67,_,_,_,hl,hw⟩
  let D := coeff k (lengthOf i) (lengthOf j) C
  have hD : 4*irregularCost 200 k (lengthOf j) ≤ D := le_max_right _ _
  have hn' : 0 ≤ D := le_trans (by unfold irregularCost level intensity; positivity) hD
  have hx : 0 ≤ cycleScale n j := by unfold cycleScale; positivity
  rw [← transcript_tower hP w s (fun q => jump i j (word w s) q ^ 2)]
  refine le_trans ?_ (allowance_bound hP hn (by norm_num) hz (by omega : s.card ≤ k)
    hsmall hn' hl₀ hu hx w)
  refine avg_compare fun p hp => ?_
  unfold Virial.RandomMatching.Connected.allowance defectCharge
  by_cases hr : defects s (s.image w) p = 0
  · rw [if_pos hr,zero_mul,add_zero]
    exact (regular_local hg hd hn hc hw hl hz hf hu ht hb hp hs ha hr (he p hp hr) hg₀).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)
  rw [if_neg hr]
  refine (irregular_local hP hn (by norm_num) hz hb ht hp hs ha i).trans ?_
  rw [mul_assoc (4*irregularCost _ _ _)]
  exact (mul_le_mul_of_nonneg_right hD (by positivity)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hx) hn')

end Window
end Virial.RandomMatching.Connected
