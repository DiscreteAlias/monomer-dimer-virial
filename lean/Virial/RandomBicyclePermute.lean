import Virial.RandomBicycleMerge

/-! Vertex permutations act on one-support restrictions. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle

variable {n t : ℕ} {s u : EdgeSet n 9} {p : Pairing n 9}

abbrev Shuffle (n : ℕ) := Equiv.Perm (Fin n)

def stubs (e : Shuffle n) : Pairing n 9 := Equiv.prodCongr e (Equiv.refl _)
def rename (e f : Shuffle n) (p : Pairing n 9) :=
  (stubs e).symm.trans (p.trans (stubs f))
def tags (e f : Shuffle n) : Equiv.Perm (Vertex n) := Equiv.sumCongr e f

theorem renamed_apply (e f : Shuffle n) (p : Pairing n 9) (i : Inverse.Stub n 9) :
    rename e f p (stubs e i) = stubs f (p i) := by
  simp [rename]

theorem renamed_image (e f : Shuffle n) (p : Pairing n 9) (s : EdgeSet n 9) :
    (s.image (stubs e)).image (rename e f p) = (s.image p).image (stubs f) := by
  rw [image_image,image_image]
  exact image_congr fun i _ => renamed_apply e f p i

theorem row_map (e : Shuffle n) (s : EdgeSet n 9) (i : Fin n) :
    row (s.image (stubs e)) (e i) = (row s i).image (stubs e) := by
  ext a
  obtain ⟨x,rfl⟩ := (stubs e).surjective a
  simp only [row,mem_filter,mem_image,(stubs e).injective.eq_iff,exists_eq_right,
    show (stubs e x).1 = e x.1 from rfl,e.injective.eq_iff]

theorem renamed_closed (e : Shuffle n) (h : Eligible s) : Eligible (s.image (stubs e)) := by
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  change (row (s.image (stubs e)) (e j)).card ≠ 1
  rw [row_map,card_image_of_injective _ (stubs e).injective]
  exact h j

theorem renamed_deg (e f : Shuffle n) (p : Pairing n 9) (s : EdgeSet n 9) (x : Vertex n) :
    deg (rename e f p) (s.image (stubs e)) (tags e f x) = deg p s x := by
  cases x with
  | inl i =>
    change (row (s.image (stubs e)) (e i)).card = _
    rw [row_map,card_image_of_injective _ (stubs e).injective]
    rfl
  | inr i =>
    change (row ((s.image (stubs e)).image (rename e f p)) (f i)).card = _
    rw [renamed_image,row_map,card_image_of_injective _ (stubs f).injective]
    rfl

theorem renamed_vertex (e f : Shuffle n) (p : Pairing n 9) (s : EdgeSet n 9) (x : Vertex n) :
    tags e f x ∈ vertices (rename e f p) (s.image (stubs e)) ↔ x ∈ vertices p s := by
  rw [mem_vertices,mem_vertices,renamed_deg]

theorem renamed_vertices (e f : Shuffle n) (p : Pairing n 9) (s : EdgeSet n 9) :
    vertices (rename e f p) (s.image (stubs e)) = (vertices p s).image (tags e f) := by
  ext y
  obtain ⟨x,rfl⟩ := (tags e f).surjective y
  simp only [renamed_vertex,mem_image,(tags e f).injective.eq_iff,exists_eq_right]

theorem rename_support (e f : Shuffle n) (h : Support p s) :
    Support (rename e f p) (s.image (stubs e)) := by
  refine ⟨⟨renamed_closed e h.closed.1,?_⟩,?_,?_⟩
  · rw [renamed_image]
    exact renamed_closed f h.closed.2
  · rw [renamed_vertices,card_image_of_injective _ (tags e f).injective,
      card_image_of_injective _ (stubs e).injective,h.size]
  · intro u hu hn he
    let a := u.image (stubs e).symm
    have ha : a.image (stubs e) = u := by
      simp [a,image_image,Function.comp_def]
    have hb : a ⊆ s := by
      intro i hi
      have hi' := mem_image_of_mem (stubs e) hi
      rw [ha] at hi'
      simpa only [mem_image,(stubs e).injective.eq_iff,exists_eq_right] using hu hi'
    have hc : a ≠ s := fun hh => he (ha.symm.trans (by rw [hh]))
    obtain ⟨x,hx,hy⟩ := h.connected a hb (hn.image _) hc
    have hd : (s \ a).image (stubs e) = s.image (stubs e) \ u := by
      conv_rhs => rw [← ha]
      ext z
      obtain ⟨i,rfl⟩ := (stubs e).surjective z
      simp only [mem_sdiff,mem_image,(stubs e).injective.eq_iff,exists_eq_right]
    exact ⟨tags e f x,by rw [← ha]; exact (renamed_vertex _ _ _ _ _).mpr hx,
      by rw [← hd]; exact (renamed_vertex _ _ _ _ _).mpr hy⟩

def move (e f : Shuffle n) (a : Datum n) : Datum n :=
  (a.1.image (stubs e),cut (a.1.image (stubs e)) (rename e f a.2))

theorem move_mem (e f : Shuffle n) {a : Datum n} (ha : a ∈ oneTable n t) :
    move e f a ∈ oneTable n t := by
  apply cut_family
  obtain ⟨hs,ho,hk⟩ := mem_family.mp (one_row ha).2
  refine mem_family.mpr ⟨rename_support e f hs,?_⟩
  rw [card_image_of_injective _ (stubs e).injective]
  exact ⟨ho,hk⟩

theorem move_vertex (e f : Shuffle n) (a : Datum n) (x : Vertex n) :
    tags e f x ∈ vertices (move e f a).2 (move e f a).1 ↔ x ∈ vertices a.2 a.1 := by
  simp only [move,same_vertices (cut_eq _ _),renamed_vertex]

theorem move_apply (e f : Shuffle n) (a : Datum n) {i : Inverse.Stub n 9} (hi : i ∈ a.1) :
    (move e f a).2 (stubs e i) = stubs f (a.2 i) :=
  (cut_eq _ _ _ (mem_image_of_mem (stubs e) hi)).trans (renamed_apply _ _ _ _)

theorem move_inj (e f : Shuffle n) : Set.InjOn (move e f) (↑(oneTable n t)) := by
  rintro ⟨s,p⟩ hp ⟨u,q⟩ hq he
  have hsu : s = u := by
    have hh : s.image (stubs e) = u.image (stubs e) := congrArg Prod.fst he
    ext i
    have hi := Iff.of_eq (congrArg (fun S : EdgeSet n 9 => stubs e i ∈ S) hh)
    simpa only [mem_image,(stubs e).injective.eq_iff,exists_eq_right] using hi
  subst u
  have h : p = q := by
    apply agree_unique (one_row hp).1 (one_row hq).1
    intro i hi
    apply (stubs f).injective
    exact (move_apply e f (s,p) hi).symm.trans ((by rw [he] :
      (move e f (s,p)).2 (stubs e i) = (move e f (s,q)).2 (stubs e i)).trans
        (move_apply e f (s,q) hi))
  rw [h]

end Virial.RandomMatching.Bicycle
