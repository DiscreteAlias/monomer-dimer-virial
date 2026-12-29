import Virial.RandomBicycleTables

/-! Combining two disjoint restrictions in the table of ordered pairs. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle
open Inverse.Estimation Inverse.Lift Stein Forcing

variable {n t : ℕ} {s u : EdgeSet n 9} {p q : Pairing n 9}

def cut (s : EdgeSet n 9) (p : Pairing n 9) := representative s (word p s)

theorem cut_mem (s : EdgeSet n 9) (p : Pairing n 9) : cut s p ∈ reps s :=
  mem_image_of_mem _ (mem_univ p)

theorem cut_eq (s : EdgeSet n 9) (p : Pairing n 9) : ∀ i ∈ s, cut s p i = p i := by
  have h : Fits (word p s) (cut s p) := by
    rw [← represents s p]
    exact word_self _ _
  exact (word_fits_iff _ _ _).mp h

theorem cut_fixed (h : p ∈ reps s) : cut s p = p := by
  obtain ⟨q,_,rfl⟩ := mem_image.mp h
  rw [cut,represents]

theorem cut_congr (h : ∀ i ∈ s, p i = q i) : cut s p = cut s q := by
  have hh := word_eq_of_fits ((show Fits (word q s) p from (word_fits_iff _ _ _).mpr h))
  unfold cut
  rw [hh]

theorem agree_unique (hp : p ∈ reps s) (hq : q ∈ reps s) (h : ∀ i ∈ s, p i = q i) :
    p = q := (cut_fixed hp).symm.trans ((cut_congr h).trans (cut_fixed hq))

theorem left_vertex (p : Pairing n 9) {i : Inverse.Stub n 9} (hi : i ∈ s) :
    Sum.inl i.1 ∈ vertices p s := by
  rw [mem_vertices]
  exact (card_pos.mpr (show (row s i.1).Nonempty from ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩)).ne'

theorem right_vertex (p : Pairing n 9) {i : Inverse.Stub n 9} (hi : i ∈ s) :
    Sum.inr (p i).1 ∈ vertices p s := by
  rw [mem_vertices]
  exact (card_pos.mpr (show (row (s.image p) (p i).1).Nonempty from
    ⟨p i,mem_filter.mpr ⟨mem_image_of_mem p hi,rfl⟩⟩)).ne'

def separate (a b : Datum n) := Disjoint (vertices a.2 a.1) (vertices b.2 b.1)

theorem separate_edges (hd : Disjoint (vertices p s) (vertices q u)) : Disjoint s u :=
  disjoint_left.mpr fun _ hx hy =>
    disjoint_left.mp hd (left_vertex p hx) (left_vertex q hy)

theorem combine_exists (hd : Disjoint (vertices p s) (vertices q u)) :
    ∃ r : Pairing n 9, (∀ i ∈ s, r i = p i) ∧ (∀ i ∈ u, r i = q i) := by
  induction u using Finset.induction_on with
  | empty => exact ⟨p,fun _ _ => rfl,by simp⟩
  | @insert x u hx ih =>
    obtain ⟨r,hr,he⟩ := ih (hd.mono_right (vertices_mono q (subset_insert _ _)))
    let e := Equiv.swap (r x) (q x)
    refine ⟨r.trans e,?_,?_⟩
    · intro i hi
      have h0 : i ≠ x := fun hh => disjoint_left.mp (separate_edges hd) hi
        (by rw [hh]; exact mem_insert_self _ _)
      have h1 : r i ≠ q x := by
        intro hh
        rw [hr i hi] at hh
        have hw := right_vertex p hi
        rw [hh] at hw
        exact disjoint_left.mp hd hw (right_vertex q (mem_insert_self x u))
      exact (Equiv.swap_apply_of_ne_of_ne (fun h => h0 (r.injective h)) h1).trans (hr i hi)
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact Equiv.swap_apply_left ..
      have h0 : i ≠ x := fun hh => hx (hh ▸ hi)
      exact (Equiv.swap_apply_of_ne_of_ne (fun h => h0 (r.injective h))
        (fun h => h0 (q.injective ((he i hi).symm.trans h)))).trans (he i hi)

def splitData (a : Joint n) : Datum n × Datum n :=
  ((a.1.1,cut a.1.1 a.2),(a.1.2,cut a.1.2 a.2))

def apartTable (n t : ℕ) :=
  (oneTable n t ×ˢ oneTable n t).filter fun z => separate z.1 z.2

theorem cut_family (hs : s ∈ family p t) : (s,cut s p) ∈ oneTable n t := by
  unfold oneTable scan
  refine mem_filter.mpr ⟨mem_univ _,cut_mem _ _,?_⟩
  rw [mem_family]
  exact ⟨(same_support (cut_eq s p)).mpr (mem_family.mp hs).1,(mem_family.mp hs).2⟩

theorem split_mem {a : Joint n} (ha : a ∈ twoTable t apart) :
    splitData a ∈ apartTable n t := by
  obtain ⟨_,hl,hr,_,hh⟩ := two_row ha
  refine mem_filter.mpr ⟨mem_product.mpr ⟨cut_family hl,cut_family hr⟩,?_⟩
  change Disjoint (vertices (cut a.1.1 a.2) a.1.1) (vertices (cut a.1.2 a.2) a.1.2)
  rw [same_vertices (cut_eq _ _),same_vertices (cut_eq _ _)]
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hh)

theorem split_inj {K : Kind n} : Set.InjOn (splitData (n := n)) {a | a ∈ twoTable t K} := by
  rintro ⟨⟨s,u⟩,p⟩ hp ⟨⟨s',u'⟩,q⟩ hq he
  change ((s,u),p) ∈ twoTable t K at hp
  change ((s',u'),q) ∈ twoTable t K at hq
  simp only [splitData,Prod.mk.injEq] at he
  obtain ⟨⟨rfl,hs⟩,rfl,hu⟩ := he
  have h : p = q := by
    apply agree_unique (two_row hp).1 (two_row hq).1
    intro i hi
    rcases mem_union.mp hi with h|h
    · rw [← cut_eq s p i h,hs,cut_eq _ _ i h]
    · rw [← cut_eq u p i h,hu,cut_eq _ _ i h]
  rw [h]

theorem split_surj {a : Datum n × Datum n} (ha : a ∈ apartTable n t) :
    ∃ z ∈ twoTable t apart, splitData z = a := by
  rcases a with ⟨⟨s,p⟩,⟨u,q⟩⟩
  obtain ⟨h0,hd⟩ := mem_filter.mp ha
  obtain ⟨hl,hr⟩ := mem_product.mp h0
  obtain ⟨hp,hs⟩ := one_row hl
  obtain ⟨hq,hu⟩ := one_row hr
  change Disjoint (vertices p s) (vertices q u) at hd
  obtain ⟨r,h1,h2⟩ := combine_exists hd
  let w := cut (s ∪ u) r
  have h3 : ∀ x ∈ s, w x = p x := fun x hx =>
    (cut_eq _ _ _ (mem_union_left u hx)).trans (h1 x hx)
  have h4 : ∀ x ∈ u, w x = q x := fun x hx =>
    (cut_eq _ _ _ (mem_union_right s hx)).trans (h2 x hx)
  have hne : s ≠ u := by
    intro he
    have hd' := separate_edges hd
    rw [← he] at hd'
    have h0' : s = ∅ := disjoint_self.mp hd'
    have hpos : Odd s.card := (mem_family.mp hs).2.1
    rw [h0',card_empty] at hpos
    exact (by simpa using hpos)
  refine ⟨((s,u),w),?_,?_⟩
  · unfold twoTable scan
    refine mem_filter.mpr ⟨mem_univ _,cut_mem _ _,mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,?_⟩⟩
    · exact mem_family.mpr ⟨(same_support h3).mpr (mem_family.mp hs).1,(mem_family.mp hs).2⟩
    · exact mem_family.mpr ⟨(same_support h4).mpr (mem_family.mp hu).1,(mem_family.mp hu).2⟩
    · refine ⟨hne,?_⟩
      change (vertices w s ∩ vertices w u).card = 0
      rw [same_vertices h3,same_vertices h4,disjoint_iff_inter_eq_empty.mp hd,card_empty]
  · change ((s,cut s w),(u,cut u w)) = ((s,p),(u,q))
    rw [cut_congr h3,cut_congr h4,cut_fixed hp,cut_fixed hq]

end Virial.RandomMatching.Bicycle
