import Virial.RandomConnectedExcursionRank

/-!
# An uncharged step cannot create a new closed row set
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

open Search
variable {n k t : ℕ} {p : Pairing n 3} {a : Prescription n 3} {A : ℝ}

variable {U T : EdgeSet n 3}

def sourceOf (p : Pairing n 3) (x : Port n) : Stub n 3 :=
  if x.1 then p.symm x.2 else x.2

def trail (p : Pairing n 3) : Port n → List Bool → EdgeSet n 3
  | _, [] => ∅
  | x, c::l => insert (sourceOf p x) (trail p (advance x (look x.1 p x.2) c) l)

theorem record_fits (ha : Fits a p) (x : Port n) : Fits (record a x (look x.1 p x.2)) p := by
  unfold record
  split
  · exact ha
  exact (extend_fits ..).mpr ⟨rfl,ha⟩

theorem record_eq (ha : Fits a p) (x : Port n) :
    known false (record a x (look x.1 p x.2)) = insert (sourceOf p x) (known false a) := by
  unfold record
  split
  · next hx =>
      symm
      apply insert_eq_of_mem
      rcases x with ⟨_|_,x⟩
      · exact hx
      change x ∈ known true a at hx
      rw [known_right ha] at hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      simpa [sourceOf] using hy
  rcases x with ⟨_|_,x⟩ <;> simp [sourceOf,known,Search.extend,look,start]

theorem trail_sub (ha : Fits a p) (x : Port n) (l : List Bool) :
    known false (endList p a x l) = known false a ∪ trail p x l := by
  induction l generalizing a x with
  | nil => simp [endList,trail]
  | cons c l ih =>
    rw [endList,trail,ih (record_fits ha x),record_eq ha]
    ext e
    simp only [mem_insert,mem_union]
    tauto

theorem peel {x : Stub n 3} (ht : T ⊆ insert x U) (hc : ClosedRows p T)
    (hf : x.1 ∉ usedRows U ∨ (p x).1 ∉ usedRows (U.image p)) : T ⊆ U := by
  have hx : x ∉ T := by
    intro hx
    rcases hf with hl|hr
    · apply no_leaf hc.1 hx
      intro y hy hxy
      exact (mem_insert.mp (ht hy)).resolve_right fun h => hl (mem_image.mpr ⟨y,h,hxy⟩)
    · apply no_leaf hc.2 (mem_image_of_mem p hx)
      intro y hy hxy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      rcases mem_insert.mp (ht hz) with rfl|hz'
      · rfl
      exact (hr (mem_image.mpr ⟨_,mem_image_of_mem p hz',hxy⟩)).elim
  exact fun _ hy => (mem_insert.mp (ht hy)).resolve_left fun hz => hx (hz ▸ hy)

theorem no_hit (ha : Fits a p) (hc : ClosedRows p T) (x : Port n) (l : List Bool)
    (ht : T ⊆ known false (endList p a x l)) (hz : hits p a x l = 0) :
    T ⊆ known false a := by
  induction l generalizing a x with
  | nil => exact ht
  | cons c l ih =>
    rw [endList] at ht
    rw [hits,Nat.add_eq_zero_iff] at hz
    have hr := ih (record_fits ha x) _ ht hz.2
    by_cases hx : x.2 ∈ known x.1 a
    · simpa only [record,hx,if_true] using hr
    rw [record_eq ha] at hr
    apply peel hr hc
    have hm : look x.1 p x.2 ∉ marked a x.1 := by
      intro hm
      simp [feeHit,hx,hm] at hz
    rcases x with ⟨_|_,x⟩
    · right
      intro he
      apply hm
      rw [marked,Bool.not_false,known_right ha]
      exact mem_product.mpr ⟨he,mem_univ _⟩
    exact .inl fun he => hm (mem_product.mpr ⟨he,mem_univ _⟩)

end Window
end Virial.RandomMatching.Connected
