import Virial.RandomConnectedFootprint

/-!
# Track discoveries and occupied rows on both sides of the transcript
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

open Search
variable {n k t : ℕ} {p : Pairing n 3} {a : Prescription n 3} {A : ℝ}

def pop (a : Prescription n 3) (b : Bool) := (usedRows (known b a)).card

def vertices (a : Prescription n 3) := pop a false + pop a true

def occupied (a : Prescription n 3) (x : Port n) := x.2.1 ∈ usedRows (known x.1 a)

theorem population (a : Prescription n 3) (b : Bool) :
    vertices a = pop a b + pop a (!b) := by cases b <;> simp [vertices,Nat.add_comm]

theorem extend_domains (a : Prescription n 3) (b : Bool) (x y : Stub n 3) :
    known b (Search.extend b x y a) = insert x (known b a) ∧
    known (!b) (Search.extend b x y a) = insert y (known (!b) a) := by
  cases b <;> simp [known,Search.extend,start]

theorem arrival (ha : Fits a p) (x : Port n) :
    look x.1 p x.2 ∈ known (!x.1) a ↔ x.2 ∈ known x.1 a := by
  rcases x with ⟨_|_,x⟩
  · change p x ∈ known true a ↔ x ∈ known false a
    rw [known_right ha]
    simp [mem_image,p.injective.eq_iff]
  change p.symm x ∈ known false a ↔ x ∈ known true a
  rw [known_right ha]
  exact ⟨fun h => mem_image.mpr ⟨_,h,p.apply_symm_apply _⟩,fun h => by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    simpa using hy⟩

theorem next_occupied (ha : Fits a p) (x : Port n) (c : Bool) :
    occupied (record a x (look x.1 p x.2)) (advance x (look x.1 p x.2) c) := by
  let y := look x.1 p x.2
  change y.1 ∈ usedRows (known (!x.1) (record a x y))
  refine mem_image_of_mem Prod.fst ?_
  unfold record
  split
  · next hx => exact (arrival ha x).mpr hx
  rw [(extend_domains ..).2]
  exact mem_insert_self ..

theorem discover (ha : Fits a p) {x : Port n} (ho : occupied a x) :
    let y := look x.1 p x.2
    let b := record a x y
    (known false b).card + vertices a =
      (known false a).card + vertices b + feeHit a x y := by
  let y := look x.1 p x.2
  change (known false (record a x y)).card + vertices a =
      (known false a).card + vertices (record a x y) + feeHit a x y
  by_cases hx : x.2 ∈ known x.1 a
  · simp [record,hx,feeHit]
  have hy : y ∉ known (!x.1) a := mt (arrival ha x).mp hx
  let B := Search.extend x.1 x.2 y a
  have he : record a x y = B := if_neg hx
  have hd : (known false B).card = (known false a).card + 1 := by
    rcases x with ⟨_|_,x⟩
    · exact ((congrArg Finset.card (extend_domains ..).1).trans (card_insert_of_notMem hx))
    exact ((congrArg Finset.card (extend_domains ..).2).trans (card_insert_of_notMem hy))
  have hr : usedRows (known x.1 B) = usedRows (known x.1 a) := by
    rw [show known x.1 B = _ from (extend_domains ..).1,usedRows,image_insert]
    exact insert_eq_of_mem ho
  have hs : usedRows (known (!x.1) B) = insert y.1 (usedRows (known (!x.1) a)) := by
    rw [show known (!x.1) B = _ from (extend_domains ..).2,usedRows,image_insert]
    rfl
  rw [he,hd,population B x.1,population a x.1]
  unfold pop
  rw [hr,hs]
  by_cases h : y.1 ∈ usedRows (known (!x.1) a)
  · rw [insert_eq_of_mem h]
    simp only [feeHit,marked,mem_product,mem_univ,and_true,hx,not_false_eq_true,true_and,h,if_true]
    omega
  rw [card_insert_of_notMem h]
  simp only [feeHit,marked,mem_product,mem_univ,and_true,hx,not_false_eq_true,true_and,h,if_false]
  omega

end Window
end Virial.RandomMatching.Connected
