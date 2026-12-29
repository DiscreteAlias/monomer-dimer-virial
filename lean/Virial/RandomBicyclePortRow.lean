import Virial.RandomBicyclePorts
import Virial.RandomBicycleMerge

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle.Explore

variable {n : ℕ} {p : Pairing n 9} {s u : EdgeSet n 9} {x y : Port n}

def slots (p : Pairing n 9) (s : EdgeSet n 9) (w : Vertex n) :=
  univ.filter fun j => lead p (w,j) ∈ s

@[simp] theorem slots_iff {w : Vertex n} {j : Fin 9} :
    j ∈ slots p s w ↔ lead p (w,j) ∈ s := by simp [slots]

theorem slots_count (p : Pairing n 9) (s : EdgeSet n 9) (w : Vertex n) :
    (slots p s w).card = deg p s w := by
  have hh (a : EdgeSet n 9) (i : Fin n) :
      (univ.filter (fun j => (i,j) ∈ a)).card = (row a i).card := by
    refine card_bij (fun j _ => (i,j)) (fun _ hj => mem_filter.mpr ⟨(mem_filter.mp hj).2,rfl⟩)
      (fun _ _ _ _ he => congrArg Prod.snd he) ?_
    rintro ⟨k,j⟩ hj
    obtain ⟨hk,rfl⟩ := mem_filter.mp hj
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hk⟩,rfl⟩
  cases w with
  | inl i => exact hh s i
  | inr i =>
    change _ = (row (s.image p) i).card
    rw [← hh]
    have he (j : Fin 9) : p.symm (i,j) ∈ s ↔ (i,j) ∈ s.image p := by
      constructor
      · exact fun h => mem_image.mpr ⟨_,h,p.apply_symm_apply _⟩
      · intro h
        obtain ⟨a,ha,he⟩ := mem_image.mp h
        rw [← he,p.symm_apply_apply]
        exact ha
    simp only [slots,lead,he]

theorem live_vertex (hx : lead p x ∈ s) : x.1 ∈ vertices p s := by
  rw [mem_vertices,← slots_count]
  exact (card_pos.mpr ⟨x.2,slots_iff.mpr hx⟩).ne'

theorem vertex_live {w : Vertex n} (hw : w ∈ vertices p s) :
    ∃ j : Fin 9, lead p (w,j) ∈ s := by
  rw [mem_vertices,← slots_count] at hw
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero hw)
  exact ⟨j,slots_iff.mp hj⟩

theorem undisturbed {w : Vertex n} (hw : w ∉ vertices p u) :
    slots p (s \ u) w = slots p s w := by
  ext j
  have h : lead p (w,j) ∉ u := fun he => hw (live_vertex (x := (w,j)) he)
  simp [h]

def pack (w : Vertex n) (S : Finset (Fin 9)) := S.image (fun j => (w,j))

@[simp] theorem mem_pack {w : Vertex n} {S : Finset (Fin 9)} :
    x ∈ pack w S ↔ x.1 = w ∧ x.2 ∈ S := by
  rcases x with ⟨i,j⟩
  simp [pack,eq_comm,and_comm]

theorem pack_card (w : Vertex n) (S : Finset (Fin 9)) : (pack w S).card = S.card :=
  card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)

end Virial.RandomMatching.Bicycle.Explore
