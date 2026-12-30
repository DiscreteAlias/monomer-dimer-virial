import Virial.RandomConnectedRecordCost

/-!
# The irregular part of the squared signed jump after averaging real records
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

theorem irregular_local (hP : Blocks P A) (hn : 0 < n) (hA : 0 ≤ A)
    (hk : A*k ≤ n) (hb : 3*(2*s.card+2*lengthOf j) ≤ k)
    (hz : 2*((lengthOf j:ℝ)*(A*k/n)) ≤ 1/2) (hp : 0 < P.mass p)
    (hs : Circuit w s) (ha : 0 < prob P (word w s)) (i : Fin m) :
    refreshed P (recordPairs w s p) (fun q => jump i j (word w s) q ^ 2) ≤
      4 * irregularCost A k (lengthOf j) * (4:ℝ)^(defects s (s.image w) p) *
        (1+cycleScale n j)^2 := by
  have ht := query_card w p s
  have hq : 3*((queried w s p).card+2*lengthOf j) ≤ k := by omega
  have h1 := prob_record_pos hp w s
  have h2 : 0 < prob P (rewiredPairs w s p) := by rw [← transport_probability hP hp ha]; exact h1
  refine (local_second hP hp ha i j 0).trans ?_
  have hx := irregular_word hP hn hA hk hq hz (p := p) h1
    (coded_mono (old_rank w p s) (Nat.le_add_left _ 1)) (c := 0) (by norm_num)
  have hy := irregular_word hP hn hA hk hq hz (p := force (word w s) p) h2 (new_rank p hs)
    (c := 0 + if j = i then 1 else 0) (by split <;> norm_num)
  refine (mul_le_mul_of_nonneg_left (add_le_add hx hy) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

def badPart (i j : Fin m) (w : Pairing n 3) (s : EdgeSet n 3) (p : Pairing n 3) :=
  if defects s (s.image w) p = 0 then 0 else jump i j (word w s) p ^ 2

theorem bad_part (hP : Blocks P A) (hn : 0 < n) (hA : 0 ≤ A)
    (hk : A*k ≤ n) (hb : 3*(2*s.card+2*lengthOf j) ≤ k)
    (hz : 2*((lengthOf j:ℝ)*(A*k/n)) ≤ 1/2)
    (hs : Circuit w s) (ha : 0 < prob P (word w s))
    (hsmall : 30 * k * hitRate n 3 k A ≤ 1)
    (hl : 1 ≤ n*cycleScale n j) (hu : cycleScale n j ≤ n) (i : Fin m) :
    expectation P (badPart i j w s) ≤
      (4*irregularCost A k (lengthOf j)) *
        (1+240*k*(A*(((k+k)*3:ℕ):ℝ))) * cycleScale n j := by
  let C := 4*irregularCost A k (lengthOf j)
  have hc : 0 ≤ C := by unfold C irregularCost level intensity; positivity
  have he : 0 ≤ cycleScale n j := by unfold cycleScale; positivity
  rw [← transcript_tower hP w s (badPart i j w s)]
  refine le_trans ?_ (allowance_bound hP hn hA hk (by omega : s.card ≤ k) hsmall hc hl hu he w)
  refine sum_le_sum fun p _ => ?_
  rcases (P.nonneg p).eq_or_lt with h|hp
  · rw [← h,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ hp.le
  have hf (q) : defects s (s.image w) (force (recordPairs w s p) q) =
      defects s (s.image w) p := by
    let G := force (recordPairs w s p) q
    have hfit : Fits (recordPairs w s p) G := force_fits _ (consistent_of_fits (word_self _ _)) q
    have h1 : s.image G = s.image p :=
      image_congr fun _ hx => (word_fits_iff _ _ _).mp hfit _ (query_sources w p s hx)
    have h2 : (s.image w).image G.symm = (s.image w).image p.symm := by
      apply image_congr
      intro y hy
      apply G.injective
      rw [G.apply_symm_apply,(word_fits_iff _ _ _).mp hfit _ (mem_union_right _ (mem_image_of_mem _ hy)),
        p.apply_symm_apply]
    change defects _ _ G = _
    unfold defects deficit
    rw [h1,h2]
  unfold Virial.RandomMatching.Connected.allowance defectCharge
  by_cases hd : defects s (s.image w) p = 0
  · simp only [refreshed,badPart,hf,hd,if_true,expectation,mul_zero,sum_const_zero,zero_mul,add_zero]
    exact mul_nonneg hc he
  simp only [refreshed,badPart,hf,hd,if_false]
  refine (irregular_local hP hn hA hk hb hz hp hs ha i).trans ?_
  change C * _ * _ ≤ C * _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left he) hc

end Window
end Virial.RandomMatching.Connected
