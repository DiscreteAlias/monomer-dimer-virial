import Virial.RandomBicyclePortRow

/-! The history of a connected exploration. All members of a class have
the same exposed edges and pending ports. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle.Explore
open Inverse.Lift

variable {n m : ℕ} {a : Datum n} {x y : Port n} {Z : EdgeSet n 9}
  {D : Finset (Vertex n)} {A : Finset (Port n)}

structure State (a : Datum n) (Z : EdgeSet n 9) (D : Finset (Vertex n))
    (A : Finset (Port n)) (m : ℕ) : Prop where
  rep : a.2 ∈ reps a.1
  closed : ClosedRows a.2 a.1
  conn : linked a.2 a.1
  sub : Z ⊆ a.1
  seen : vertices a.2 Z ⊆ D
  good : D ⊆ vertices a.2 a.1
  root : D.Nonempty
  pending : front a.2 (a.1 \ Z) D = A
  bound : (a.1 \ Z).card ≤ m

theorem State.stop (h : State a Z D ∅ m) : a.1 = Z := by
  have bad {w : Vertex n} (hw : w ∈ D) (hv : w ∈ vertices a.2 (a.1 \ Z)) : False := by
    obtain ⟨j,hj⟩ := vertex_live hv
    have hx : (w,j) ∈ front a.2 (a.1 \ Z) D := front_iff.mpr ⟨hj,hw⟩
    rw [h.pending] at hx
    exact notMem_empty _ hx
  by_contra he
  rcases Z.eq_empty_or_nonempty with hh|hh
  · obtain ⟨w,hw⟩ := h.root
    exact bad hw (by rw [hh,sdiff_empty]; exact h.good hw)
  · obtain ⟨w,hw,hv⟩ := h.conn Z h.sub hh (Ne.symm he)
    exact bad (h.seen hw) hv

theorem State.at_port (h : State a Z D A m) (hx : x ∈ A) :
    lead a.2 x ∈ a.1 \ Z ∧ x.1 ∈ D := by
  rw [← h.pending] at hx
  exact front_iff.mp hx

theorem State.width (h : State a Z D A m) : A.card ≤ 2*m := by
  rw [← h.pending]
  exact (card_le_card (filter_subset _ _)).trans
    ((live_count _ _).trans (Nat.mul_le_mul_left _ h.bound))

def rest (a : Datum n) (y : Port n) := (slots a.2 a.1 y.1).erase y.2

theorem State.rest_size (h : State a Z D A m) (hx : x ∈ A) (he : peer a.2 x = y) :
    1 ≤ (rest a y).card := by
  have hh : lead a.2 y ∈ a.1 := by
    rw [← he,peer_lead]
    exact (mem_sdiff.mp (h.at_port hx).1).1
  have hd := deg_ge h.closed (live_vertex (x := y) hh)
  rw [rest,card_erase_of_mem (slots_iff.mpr hh : y.2 ∈ slots a.2 a.1 y.1),slots_count]
  omega

theorem State.peer_mem (h : State a Z D A m) (hx : x ∈ A) (he : peer a.2 x = y)
    (hy : y.1 ∈ D) : y ∈ A := by
  rw [← h.pending,front_iff,← he,peer_lead,he]
  exact ⟨(h.at_port hx).1,hy⟩

def advance (A : Finset (Port n)) (D : Finset (Vertex n)) (x y : Port n)
    (S : Finset (Fin 9)) :=
  if y.1 ∈ D then (A.erase x).erase y else A.erase x ∪ pack y.1 S

theorem State.update (h : State a Z D A m) (hx : x ∈ A) (he : peer a.2 x = y) :
    front a.2 ((a.1 \ Z).erase (lead a.2 x)) (insert y.1 D) =
      advance A D x y (rest a y) := by
  have hd := (h.at_port hx).2
  unfold advance
  split
  next hy =>
    rw [insert_eq_of_mem hy,← h.pending]
    ext z
    simp only [front,live_erase,he,mem_filter,mem_erase]
    tauto
  next hy =>
    have hn : y.1 ∉ vertices a.2 Z := fun hh => hy (h.seen hh)
    have hr : rest a y = (slots a.2 (a.1 \ Z) y.1).erase y.2 := by
      rw [undisturbed hn,rest]
    rw [hr,← h.pending]
    ext z
    simp only [front,live_erase,he,mem_filter,mem_erase,mem_union,mem_pack,mem_insert]
    by_cases hz : z.1 = y.1
    · have h1 : z.1 ∉ D := by rw [hz]; exact hy
      have h2 : z ≠ x := fun h' => h1 (by rw [h']; exact hd)
      have h3 : z ≠ y ↔ z.2 ≠ y.2 := not_congr ⟨fun e => congrArg Prod.snd e,Prod.ext hz⟩
      simp only [← hz,live_iff,slots_iff,Prod.mk.eta,h1,h2,h3]
      tauto
    · have h1 : z ≠ y := fun h' => hz (congrArg Prod.fst h')
      simp [hz,h1,and_assoc]

end Virial.RandomMatching.Bicycle.Explore
