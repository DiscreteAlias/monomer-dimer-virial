import Virial.RandomBicycleSearch

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle.Explore

variable {n m : ℕ} {a : Datum n} {x y : Port n} {Z : EdgeSet n 9}
  {D : Finset (Vertex n)} {A : Finset (Port n)}

theorem State.next (h : State a Z D A (m+1)) (hx : x ∈ A) (he : peer a.2 x = y) :
    State a (insert (lead a.2 x) Z) (insert y.1 D) (advance A D x y (rest a y)) m := by
  obtain ⟨hl,hd⟩ := h.at_port hx
  have hs : a.1 \ insert (lead a.2 x) Z = (a.1 \ Z).erase (lead a.2 x) := by
    ext i
    simp only [mem_sdiff,mem_insert,mem_erase]
    tauto
  have hcl : Supported a.2 a.1 (insert y.1 D) :=
    fun w hw h0 => h.closed w hw (fun he' => h0 (mem_insert_of_mem he'))
  have hcn : Reached a.2 a.1 (insert y.1 D) := by
    intro u hu hu'
    obtain ⟨w,hw,hd'⟩ := h.conn u hu hu'
    exact ⟨w,hw,hd'.imp_left (fun t => mem_insert_of_mem t)⟩
  refine ⟨h.rep,hcl,hcn,insert_subset (mem_sdiff.mp hl).1 h.sub,?_,?_,
    insert_nonempty _ _,by rw [hs]; exact h.update hx he,?_⟩
  · intro w hw
    obtain ⟨j,hj⟩ := vertex_live hw
    rcases mem_insert.mp hj with hj|hj
    · have hh : (w,j) ∈ live a.2 {lead a.2 x} := live_iff.mpr (mem_singleton.mpr hj)
      have hk := live_erase a.2 {lead a.2 x} x
      have hcase : (w,j) = x ∨ (w,j) = peer a.2 x := by
        by_contra! hn
        have hh' := mem_erase.mpr ⟨hn.2,mem_erase.mpr ⟨hn.1,hh⟩⟩
        rw [← hk,live_iff] at hh'
        simp at hh'
      rcases hcase with h1|h1
      · exact mem_insert_of_mem (show w ∈ D by change (w,j).1 ∈ D; rw [h1]; exact hd)
      · exact mem_insert.mpr (Or.inl (congrArg Prod.fst (h1.trans he)))
    · exact mem_insert_of_mem (h.seen (live_vertex (x := (w,j)) hj))
  · refine insert_subset (live_vertex (x := y) ?_) h.good
    rw [← he,peer_lead]
    exact (mem_sdiff.mp hl).1
  · rw [hs,card_erase_of_mem hl]
    have := h.bound
    omega

theorem State.grow (h : State a Z D A m) (hx : x ∈ A)
    (hy : y.1 ∉ D) (S : Finset (Fin 9)) :
    (advance A D x y S).card = A.card - 1 + S.card := by
  have hd : Disjoint (A.erase x) (pack y.1 S) := by
    apply disjoint_left.mpr
    intro z hz hw
    have hh := (h.at_port (mem_erase.mp hz).2).2
    rw [(mem_pack.mp hw).1] at hh
    exact hy hh
  rw [advance,if_neg hy,card_union_of_disjoint hd,pack_card,card_erase_of_mem hx]

theorem State.shrink (h : State a Z D A m) (hx : x ∈ A) (he : peer a.2 x = y)
    (hy : y.1 ∈ D) (S : Finset (Fin 9)) :
    (advance A D x y S).card + 2 = A.card := by
  have hy' := h.peer_mem hx he hy
  have hz : y ∈ A.erase x := mem_erase.mpr ⟨he ▸ peer_ne a.2 x,hy'⟩
  have hp := card_pos.mpr (show (A.erase x).Nonempty from ⟨y,hz⟩)
  rw [advance,if_pos hy,card_erase_of_mem hz,card_erase_of_mem hx]
  rw [card_erase_of_mem hx] at hp
  omega

end Virial.RandomMatching.Bicycle.Explore
