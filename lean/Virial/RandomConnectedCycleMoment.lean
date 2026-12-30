import Virial.RandomConnectedCrossings
import Virial.RandomConnectedSecondScan
import Virial.RandomConnectedRecordRank
import Virial.RandomConnectedPieces

/-!
# Physical cycle second moments for several components and arbitrary frozen records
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

variable {U : EdgeSet n 3}
  (hP : Blocks P A) (hn : 0 < n) (hA : 0 ≤ A) (hk : A*k ≤ n)
  (hb : 3*(a.length+2*j) ≤ k)
  (hd : ∀ p, Fits a p → coded p U d)
  (he : known false a = U) (ha : 0 < prob P a)
  (hz : 2*((j:ℝ)*(A*k/n)) ≤ 1/2)

include hP hn hA hk hb hd he ha hz

theorem many_second (t : ℕ) :
    refreshed P a (fun q => ((several U j t q).card:ℝ)^2) ≤
      bill d (tested U j).card t ((j:ℝ)*(A*k/n)) := by
  subst U
  exact second_scan (S := several (known false a) j t) hP hn hA hk hb (tested_len _ _)
    (fun _ _ _ hs => (mem_filter.mp (mem_filter.mp hs).1).1) hd
    (fun _ hp => several_read hp j t) ha hz

theorem fresh_second :
    refreshed P a (fun q => ((unfrozen U j q).card:ℝ)^2) ≤
      bill d (tested U j).card 1 ((j:ℝ)*(A*k/n)) := by
  subst U
  exact second_scan (S := unfrozen (known false a) j) hP hn hA hk hb (tested_len _ _)
    (fun _ _ _ hs => (mem_filter.mp (mem_filter.mp hs).1).1) hd
    (fun _ hp => unfrozen_read hp j) ha hz

theorem arbitrary_second (c : ℝ) :
    refreshed P a (fun q => ((meets U j q).card - c)^2) ≤
      4 * (4^d + c^2 + bill d (tested U j).card 1 ((j:ℝ)*(A*k/n))) := by
  have hh := fresh_second hP hn hA hk hb hd he ha hz
  let Z := fun q => ((unfrozen U j q).card:ℝ)
  have hw (q) (hq : Fits a q) :
      ((meets U j q).card - c)^2 ≤ 4 * (4^d + c^2 + (Z q)^2) := by
    let C := (meets U j q).filter fun s => s ⊆ U
    have hc : C.card ≤ 2^d := by
      refine le_trans (card_le_card ?_) (frozen_count (hd q hq) j)
      intro s hs
      obtain ⟨hs,ht⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨(mem_filter.mp hs).1,ht⟩
    have hs : ((C.card:ℝ))^2 ≤ (4:ℝ)^d := by
      rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,mul_comm,pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hc) _
    have hx : (C.card:ℝ) + Z q = (meets U j q).card := by
      unfold Z unfrozen C
      exact_mod_cast card_filter_add_card_filter_not (s := meets U j q) (fun s => s ⊆ U)
    rw [← hx]
    nlinarith only [hs,sq_nonneg ((C.card:ℝ) - Z q),sq_nonneg (C.card+Z q+c),sq_nonneg c]
  have hf := res_mono (P := P) hw
  rw [refresh_eq hP,refresh_eq hP] at hf
  refine (le_of_mul_le_mul_left hf ha).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl ((4:ℝ)^d + c^2)) hh) (by norm_num : (0:ℝ) ≤ 4))
  unfold refreshed expectation Z
  simp only [mul_left_comm (P.mass _) 4,mul_add,sum_add_distrib,← mul_sum,← sum_mul,Lift.total,one_mul]

end Window
end Virial.RandomMatching.Connected
