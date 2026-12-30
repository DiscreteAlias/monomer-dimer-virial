import Virial.RandomConnectedFrozenCode
import Virial.RandomConnectedExcursions

/-!
# Tracing a route charges at most one feedback bit per fresh hit
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

open Search
variable {n k t : ℕ} {p : Pairing n 3} {a : Prescription n 3} {A : ℝ}

theorem known_right (ha : Fits a p) :
    known true a = (known false a).image p := by
  ext y
  simp only [known, List.mem_toFinset,List.mem_map,mem_image]
  constructor
  · rintro ⟨e,he,h⟩
    exact ⟨e.1,⟨e,he,rfl⟩,(ha e he).trans h⟩
  rintro ⟨x,⟨e,he,rfl⟩,h⟩
  exact ⟨e,he,(ha e he).symm.trans h⟩

theorem rank_step {d : ℕ} (ha : Fits a p) (hc : coded p (known false a) d)
    (x : Port n) :
    coded p (known false (record a x (look x.1 p x.2)))
      (d + feeHit a x (look x.1 p x.2)) := by
  by_cases hx : x.2 ∈ known x.1 a
  · simpa only [record,feeHit,hx,if_true,not_true_eq_false,false_and,if_false,Nat.add_zero] using hc
  simp only [record,feeHit,hx,if_false,not_false_eq_true,true_and]
  rcases x with ⟨_|_,x⟩
  · have he : known false (Search.extend false x (p x) a) = insert x (known false a) := by
      simp [known,Search.extend,start]
    change coded p (known false (Search.extend false x (p x) a)) (d + if p x ∈ marked a false then 1 else 0)
    rw [he]
    split
    · exact coded_hit hc x
    next hh =>
      refine coded_leaf hc x (.inr ?_)
      intro hr
      apply hh
      rw [marked,Bool.not_false,known_right ha]
      exact mem_product.mpr ⟨hr,mem_univ _⟩
  have he : known false (Search.extend true x (p.symm x) a) =
      insert (p.symm x) (known false a) := by simp [known,Search.extend,start]
  change coded p (known false (Search.extend true x (p.symm x) a))
    (d + if p.symm x ∈ marked a true then 1 else 0)
  rw [he]
  split
  · exact coded_hit hc _
  next hh =>
    exact coded_leaf hc _ (.inl fun h => hh (mem_product.mpr ⟨h,mem_univ _⟩))

theorem end_rank {d : ℕ} (ha : Fits a p) (hc : coded p (known false a) d)
    (x : Port n) (l : List Bool) :
    coded p (known false (endList p a x l)) (d + hits p a x l) := by
  induction l generalizing a x d with
  | nil => exact hc
  | cons c l ih =>
    rw [endList,hits]
    rw [← Nat.add_assoc]
    refine ih ?_ (rank_step ha hc x) _
    unfold record
    split
    · exact ha
    exact (extend_fits ..).mpr ⟨rfl,ha⟩

end Window
end Virial.RandomMatching.Connected
