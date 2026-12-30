import Virial.RandomConnectedFootprint
import Virial.RandomConnectedEndMass
import Virial.RandomConnectedHitWeight

/-!
# Every circuit reading costs either a frozen code or a fresh return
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

def readsAt (p : Pairing n 3) (a : Prescription n 3) (t : ℕ)
    (i : Port n × List Bool) := if t ≤ hits p a i.1 i.2 then (1:ℝ) else 0

def displays (R : Finset (Port n × List Bool)) (p : Pairing n 3)
    (a : Prescription n 3) (t : ℕ) (T : Finset (EdgeSet n 3)) :=
  ∀ s ∈ T, ∃ i ∈ R, trail p i.1 i.2 = s ∧ t ≤ hits p a i.1 i.2

theorem display_le {T : Finset (EdgeSet n 3)} (h : displays R p a t T) :
    (T.card:ℝ) ≤ ∑ i ∈ R, readsAt p a t i := by
  let W := R.filter fun i => t ≤ hits p a i.1 i.2
  have hw : T ⊆ W.image (fun i => trail p i.1 i.2) := by
    intro s hs
    obtain ⟨i,hi,he,ht⟩ := h s hs
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,ht⟩,he⟩
  refine (Nat.cast_le.mpr ((card_le_card hw).trans card_image_le)).trans_eq ?_
  simp [readsAt,← sum_filter,W]

theorem total_le {b : Prescription n 3} {T : Finset (EdgeSet n 3)}
    (h : displays R p a t T) (hs : T ⊆ circuits p j)
    (hb : Fits b p) (hd : coded p (known false b) d) :
    (T.card:ℝ) ≤ 2^d + ∑ i ∈ R, readsAt p b 1 i := by
  let W := T.filter fun s => ¬s ⊆ known false b
  let C := (circuits p j).filter fun s => s ⊆ known false b
  have hsub : T ⊆ C ∪ W := by
    intro s he
    by_cases h : s ⊆ known false b
    · exact mem_union_left _ (mem_filter.mpr ⟨hs he,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨he,h⟩)
  have hw : displays R p b 1 W := by
    intro s he
    obtain ⟨he,hf⟩ := mem_filter.mp he
    obtain ⟨i,hi,eq,_⟩ := h s he
    refine ⟨i,hi,eq,Nat.one_le_iff_ne_zero.mpr fun hz => hf ?_⟩
    apply no_hit hb (mem_circuits.mp (hs he)).2.1 i.1 i.2 _ hz
    rw [trail_sub hb,eq]
    exact subset_union_right
  have hcn : (C.card:ℝ) ≤ 2^d := by exact_mod_cast frozen_count hd j
  have hn := (card_le_card hsub).trans (card_union_le C W)
  exact (show (T.card:ℝ) ≤ C.card+(W.card:ℝ) by exact_mod_cast hn).trans
    (add_le_add hcn (display_le hw))

theorem end_length (p : Pairing n 3) (a : Prescription n 3) (x : Port n) (l : List Bool) :
    (endList p a x l).length ≤ a.length + l.length := by
  induction l generalizing a x with
  | nil => exact le_rfl
  | cons c l ih =>
    rw [endList,List.length_cons]
    apply (ih _ _).trans
    unfold record
    split <;> simp only [Search.extend,List.length_cons] <;> omega

end Window
end Virial.RandomMatching.Connected
