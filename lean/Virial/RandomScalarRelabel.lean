import Virial.RandomCircuitPatterns
import Virial.RandomSimpleCyclesParity

/-!
# Transport of a circuit along two row embeddings

The stub indices stay fixed while vertices on the two sides are renamed
independently. The prescribed matching only needs to agree on the selected
edges. The forcing construction supplies a completion in either direction.
-/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Stein.Scalar.Relabel

variable {a n r d : ℕ}

abbrev Stub (a r : ℕ) := Fin a × Fin r

def stub (u : Fin a ↪ Fin n) (x : Stub a r) : Stub n r := (u x.1, x.2)

theorem stub_injective (u : Fin a ↪ Fin n) : Function.Injective (stub (r := r) u) := by
  intro x y h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext (u.injective h₁) h₂

theorem eligible_stub (u : Fin a ↪ Fin n) (s : EdgeSet a r) :
    Eligible (s.image (stub u)) ↔ Eligible s := by
  constructor
  · intro h i
    have ht := h (u i)
    rw [filter_image, card_image_of_injective _ (stub_injective u)] at ht
    simpa only [stub, u.injective.eq_iff] using ht
  · intro h i
    rw [filter_image, card_image_of_injective _ (stub_injective u)]
    by_cases hi : ∃ j, u j = i
    · obtain ⟨j,rfl⟩ := hi
      simpa only [stub, u.injective.eq_iff] using h j
    · have he : s.filter (fun x => (stub u x).1 = i) = ∅ := by
        exact eq_empty_iff_forall_notMem.mpr fun x hx => hi ⟨x.1,(mem_filter.mp hx).2⟩
      rw [he]
      simp

theorem occupied_stub (u : Fin a ↪ Fin n) (s : EdgeSet a r) :
    occupiedRows (s.image (stub u)) = (occupiedRows s).image u := by
  simp only [occupiedRows, image_image, Function.comp_def, stub]

theorem transport_image {u v : Fin a ↪ Fin n} {s : EdgeSet a r}
    {p : Pairing a r} {q : Pairing n r}
    (h : ∀ x ∈ s, q (stub u x) = stub v (p x)) :
    (s.image (stub u)).image q = (s.image p).image (stub v) := by
  rw [image_image, image_image]
  exact image_congr fun x hx => h x hx

theorem transport_circuit {u v : Fin a ↪ Fin n} {s : EdgeSet a r}
    {p : Pairing a r} {q : Pairing n r}
    (h : ∀ x ∈ s, q (stub u x) = stub v (p x)) :
    s.image (stub u) ∈ circuits q d ↔ s ∈ circuits p d := by
  have hc (t : EdgeSet a r) (ht : t ⊆ s) :
      ClosedRows q (t.image (stub u)) ↔ ClosedRows p t := by
    have he : ∀ x ∈ t, q (stub u x) = stub v (p x) := fun x hx => h x (ht hx)
    rw [ClosedRows, ClosedRows, transport_image he, eligible_stub, eligible_stub]
  rw [mem_circuits, mem_circuits, card_image_of_injective _ (stub_injective u)]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨(hc s (Subset.refl _)).mp h₁, ?_, ?_⟩
    · obtain ⟨_,hy⟩ := h₂
      obtain ⟨x,hx,_⟩ := mem_image.mp hy
      exact ⟨x,hx⟩
    · intro t ht hclosed hne
      have he := h₃ _ (image_mono (stub u) ht) ((hc t ht).mpr hclosed) (hne.image _)
      have he' := congrArg card he
      rw [card_image_of_injective _ (stub_injective u),
        card_image_of_injective _ (stub_injective u)] at he'
      exact eq_of_subset_of_card_le ht he'.ge
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨(hc s (Subset.refl _)).mpr h₁,h₂.image _,?_⟩
    intro t ht hclosed hne
    let z := s.filter (fun x => stub u x ∈ t)
    have hz : z ⊆ s := filter_subset _ _
    have he : z.image (stub u) = t := by
      ext y
      constructor
      · intro hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        exact (mem_filter.mp hx).2
      · intro hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp (ht hy)
        exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hy⟩,rfl⟩
    rw [← he] at hclosed hne ⊢
    obtain ⟨_,hy⟩ := hne
    obtain ⟨x,hx,_⟩ := mem_image.mp hy
    rw [h₃ z hz ((hc z hz).mp hclosed) ⟨x,hx⟩]

private theorem realize (s : EdgeSet a r) (f g : Stub a r → Stub n r)
    (hf : Set.InjOn f (s : Set (Stub a r))) (hg : Set.InjOn g (s : Set (Stub a r))) :
    ∃ q : Pairing n r, ∀ x ∈ s, q (f x) = g x := by
  let w : Prescription n r := s.toList.map fun x => (f x,g x)
  have h : Forcing.Consistent w := by
    intro d hd e he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp he
    have hx' := mem_toList.mp hx
    have hy' := mem_toList.mp hy
    exact ⟨fun hxy => congrArg g (hf hx' hy' hxy),fun hxy => congrArg f (hg hx' hy' hxy)⟩
  refine ⟨Forcing.force w (Equiv.refl _),fun x hx => ?_⟩
  exact Forcing.force_fits w h (Equiv.refl _) (f x,g x)
    (List.mem_map.mpr ⟨x,mem_toList.mpr hx,rfl⟩)

theorem expand (u v : Fin a ↪ Fin n) (p : Pairing a r) (s : EdgeSet a r) :
    ∃ q : Pairing n r, ∀ x ∈ s, q (stub u x) = stub v (p x) :=
  realize s (stub u) (stub v ∘ p) (stub_injective u).injOn
    ((stub_injective v).comp p.injective).injOn

private theorem in_range (u : Fin a ↪ Fin n) {s : EdgeSet n r}
    (hs : occupiedRows s = univ.image u) {x : Stub n r} (hx : x ∈ s) :
    ∃ y : Stub a r, stub u y = x := by
  have h : x.1 ∈ occupiedRows s := mem_image.mpr ⟨x,hx,rfl⟩
  rw [hs] at h
  obtain ⟨j,_,hj⟩ := mem_image.mp h
  exact ⟨(j,x.2),Prod.ext hj rfl⟩

theorem restrict (ha : 0 < a) (hr : 0 < r) (u v : Fin a ↪ Fin n)
    (q : Pairing n r) (s : EdgeSet n r)
    (hl : occupiedRows s = univ.image u) (hh : occupiedRows (s.image q) = univ.image v) :
    ∃ p : Pairing a r, ∃ t : EdgeSet a r, t.image (stub u) = s ∧
      ∀ x ∈ t, q (stub u x) = stub v (p x) := by
  let t : EdgeSet a r := univ.filter fun x => stub u x ∈ s
  have ht : t.image (stub u) = s := by
    ext x
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hy).2
    · intro hx
      obtain ⟨y,rfl⟩ := in_range u hl hx
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  have hg (x : Stub a r) : ∃ y : Stub a r, x ∈ t → q (stub u x) = stub v y := by
    by_cases hx : x ∈ t
    · obtain ⟨y,hy⟩ := in_range v hh (mem_image_of_mem q (mem_filter.mp hx).2)
      exact ⟨y,fun _ => hy.symm⟩
    · exact ⟨(⟨0,ha⟩,⟨0,hr⟩),fun h => (hx h).elim⟩
  choose g h using hg
  have hinj : Set.InjOn g (t : Set (Stub a r)) := by
    intro x hx y hy he
    apply stub_injective u
    apply q.injective
    rw [h x hx,h y hy,he]
  obtain ⟨p,hp⟩ := realize t id g Function.injective_id.injOn hinj
  refine ⟨p,t,ht,fun x hx => ?_⟩
  have he : p x = g x := hp x hx
  rw [he,h x hx]

end Virial.RandomMatching.Stein.Scalar.Relabel
