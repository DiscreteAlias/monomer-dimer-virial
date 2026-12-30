import Virial.RandomConnectedReread

/-!
# Joint charge of the first traversal and all second circuits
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

theorem pair_read (i : Port n × List Bool) (hi : i ∈ R) :
    restricted P a (fun p => readsAt p a t i * (S p).card) ≤
      restricted P a (fun p => (2^d + R.card * ((j:ℝ)*(A*k/n))) *
        charge t (hits p a i.1 i.2)) := by
  apply end_compare i.1 i.2
  intro p hp
  let b := endList p a i.1 i.2
  let c := hits p a i.1 i.2
  let u := (R.card:ℝ) * ((j:ℝ)*(A*k/n))
  have he (q) (hq : Fits b q) : hits q a i.1 i.2 = c := ending hp _ _ hq
  have hf (q) (hq : Fits b q) : Fits a q := nested _ _ _ _ hq
  have hm : 0 ≤ u := by unfold u; positivity
  by_cases ht : t ≤ c
  · have hb' : 3*(b.length+j) ≤ k := by
      have hl : b.length ≤ a.length+j := (end_length _ _ _ _).trans_eq (by rw [hr i hi])
      omega
    have hd' (q) (hq : Fits b q) : coded q (known false b) (d+c) :=
      coded_local (end_rank hp (hd p hp) i.1 i.2)
        (fun _ hx => exposed_eq hx hq (end_fits hp _ _))
    have hw (q) (hq : Fits b q) (s) (hx : s ∈ S q) :
        ∃ i ∈ R, trail q i.1 i.2 = s := by
      obtain ⟨e,he,hg,_⟩ := hu q (hf q hq) _ hx
      exact ⟨e,he,hg⟩
    calc
      _ ≤ restricted P b (fun q => (S q).card) :=
        res_mono fun q hq => by simp [readsAt,he q hq,ht]
      _ ≤ prob P b * (2^(d+c) + u) :=
        reread hP hn hA hk hb' hr (fun q hq => hs q (hf q hq)) hd' hw
      _ ≤ prob P b * ((2^d + u)*2^c) := by
        apply mul_le_mul_of_nonneg_left _ (Lift.nonneg P b)
        rw [pow_add,add_mul]
        exact add_le_add le_rfl (le_mul_of_one_le_right hm (one_le_pow₀ (by norm_num)))
      _ ≤ _ := by
        rw [← res_const]
        exact res_mono fun q hq => by simp only [charge,he q hq,if_pos ht,u,le_refl]
  exact res_mono fun q hq => by simp [readsAt,charge,he q hq,ht]

end Window
end Virial.RandomMatching.Connected
