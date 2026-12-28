import Virial.RandomScalarRelabel

/-!
# Counting circuit prescriptions by occupied row sets

The canonical list attached to a prescription can be forgotten in favour
of its finite graph of stub pairs. A circuit of length 2a occupies exactly
a rows on each side. Each pair of prescribed row sets therefore has the
same number of prescriptions as the model with exactly a rows on each side.
-/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Stein.Scalar
namespace Relabel

variable {a n r m : ℕ}

abbrev Code (n r : ℕ) := Finset (Stub n r × Stub n r)

def encode (p : Pairing n r) (s : EdgeSet n r) : Code n r :=
  s.image fun x => (x,p x)

theorem word_encode (p : Pairing n r) (s : EdgeSet n r) :
    (word p s).toFinset = encode p s := by
  ext x
  simp only [List.mem_toFinset, word, List.mem_map, mem_toList, encode, mem_image]

theorem encode_left (p : Pairing n r) (s : EdgeSet n r) :
    (encode p s).image Prod.fst = s := by
  simp only [encode, image_image, Function.comp_def, image_id']

theorem encode_right (p : Pairing n r) (s : EdgeSet n r) :
    (encode p s).image Prod.snd = s.image p := by
  simp only [encode, image_image, Function.comp_def]

def codes (n r : ℕ) (i : Fin (m+1)) : Finset (Code n r) :=
  (circuitPatterns n r m i).image List.toFinset

theorem mem_codes {i : Fin (m+1)} {z : Code n r} :
    z ∈ codes n r i ↔ ∃ p : Pairing n r, ∃ s ∈ circuits p i.val, encode p s = z := by
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    obtain ⟨p,s,hs,rfl⟩ := mem_circuitPatterns.mp hu
    exact ⟨p,s,hs,(word_encode p s).symm⟩
  · rintro ⟨p,s,hs,rfl⟩
    exact mem_image.mpr ⟨word p s,mem_circuitPatterns.mpr ⟨p,s,hs,rfl⟩,word_encode p s⟩

theorem codes_card (n r : ℕ) (i : Fin (m+1)) :
    (codes n r i).card = (circuitPatterns n r m i).card := by
  unfold codes
  apply card_image_of_injOn
  intro u hu v hv he
  obtain ⟨p,s,_,rfl⟩ := mem_circuitPatterns.mp hu
  obtain ⟨q,t,_,rfl⟩ := mem_circuitPatterns.mp hv
  rw [word_encode, word_encode] at he
  have h : s = t := by
    simpa only [encode_left] using congrArg (fun z : Code n r => z.image Prod.fst) he
  subst t
  apply word_eq_of_fits
  refine (word_fits_iff p q s).mpr ?_
  intro x hx
  have hm : (x,p x) ∈ encode q s := by
    rw [← he]
    exact mem_image.mpr ⟨x,hx,rfl⟩
  obtain ⟨y,_,hy⟩ := mem_image.mp hm
  have hyx : y = x := congrArg Prod.fst hy
  subst y
  exact congrArg Prod.snd hy

def rows (z : Code n r) : Finset (Fin n) × Finset (Fin n) :=
  (occupiedRows (z.image Prod.fst),occupiedRows (z.image Prod.snd))

theorem rows_encode (p : Pairing n r) (s : EdgeSet n r) :
    rows (encode p s) = (occupiedRows s,occupiedRows (s.image p)) := by
  rw [rows, encode_left, encode_right]

theorem row_sizes {i : Fin (m+1)} (hi : i.val = 2*a) {p : Pairing n r} {s : EdgeSet n r}
    (hs : s ∈ circuits p i.val) :
    (occupiedRows s).card = a ∧ (occupiedRows (s.image p)).card = a := by
  obtain ⟨h,hc⟩ := mem_circuits.mp hs
  have h₁ := hc.doubleRows.1.card_eq
  have h₂ := hc.doubleRows.2.card_eq
  rw [card_image_of_injective _ p.injective] at h₂
  omega

def rename (u v : Fin a ↪ Fin n) (x : Stub a r × Stub a r) : Stub n r × Stub n r :=
  (stub u x.1,stub v x.2)

theorem rename_injective (u v : Fin a ↪ Fin n) :
    Function.Injective (rename (r := r) u v) := by
  intro x y h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext (stub_injective u h₁) (stub_injective v h₂)

theorem encode_transport {u v : Fin a ↪ Fin n} {s : EdgeSet a r}
    {p : Pairing a r} {q : Pairing n r}
    (h : ∀ x ∈ s, q (stub u x) = stub v (p x)) :
    (encode p s).image (rename u v) = encode q (s.image (stub u)) := by
  unfold encode
  rw [image_image, image_image]
  refine image_congr fun x hx => ?_
  exact Prod.ext rfl (h x hx).symm

theorem fiber_eq (ha : 0 < a) (hr : 0 < r) (u v : Fin a ↪ Fin n)
    (i : Fin (m+1)) (hi : i.val = 2*a) :
    ((codes n r i).filter fun z => rows z = (univ.image u,univ.image v)) =
      (codes a r i).image (fun z => z.image (rename u v)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
    obtain ⟨q,s,hs,rfl⟩ := mem_codes.mp h₁
    rw [rows_encode] at h₂
    obtain ⟨p,t,h₃,h₄⟩ := restrict ha hr u v q s (congrArg Prod.fst h₂) (congrArg Prod.snd h₂)
    have ht : t ∈ circuits p i.val := (transport_circuit h₄).mp (by rw [h₃]; exact hs)
    exact mem_image.mpr ⟨encode p t,mem_codes.mpr ⟨p,t,ht,rfl⟩,
      by rw [encode_transport h₄,h₃]⟩
  · intro hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨p,t,ht,rfl⟩ := mem_codes.mp hy
    obtain ⟨q,hq⟩ := expand u v p t
    rw [encode_transport hq]
    refine mem_filter.mpr ⟨mem_codes.mpr ⟨q,_,(transport_circuit hq).mpr ht,rfl⟩,?_⟩
    have h := row_sizes hi ht
    have h₁ : occupiedRows t = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [h.1, card_univ, Fintype.card_fin])
    have h₂ : occupiedRows (t.image p) = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [h.2, card_univ, Fintype.card_fin])
    rw [rows_encode, transport_image hq, occupied_stub, occupied_stub, h₁, h₂]

private theorem row_embedding {s : Finset (Fin n)} (hs : s.card = a) :
    ∃ u : Fin a ↪ Fin n, univ.image u = s := by
  let e : Fin a ≃ s := (Finset.equivFinOfCardEq hs).symm
  let u : Fin a ↪ Fin n := ⟨fun j => (e j).val,
    fun _ _ h => e.injective (Subtype.ext h)⟩
  refine ⟨u,?_⟩
  ext y
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact (e j).property
  · intro h
    obtain ⟨j,hj⟩ := e.surjective ⟨y,h⟩
    exact mem_image.mpr ⟨j,mem_univ _,congrArg Subtype.val hj⟩

theorem fiber_card (ha : 0 < a) (hr : 0 < r) (i : Fin (m+1)) (hi : i.val = 2*a)
    {s t : Finset (Fin n)} (hs : s.card = a) (ht : t.card = a) :
    ((codes n r i).filter fun z => rows z = (s,t)).card = (codes a r i).card := by
  obtain ⟨u,hu⟩ := row_embedding hs
  obtain ⟨v,hv⟩ := row_embedding ht
  rw [← hu, ← hv, fiber_eq ha hr u v i hi]
  exact card_image_of_injective _ (image_injective (rename_injective u v))

end Relabel
open Relabel

theorem circuitPatterns_card {a n r m : ℕ} (ha : 0 < a) (hr : 0 < r)
    (i : Fin (m+1)) (hi : i.val = 2*a) :
    (circuitPatterns n r m i).card = (n.choose a)^2 * (circuitPatterns a r m i).card := by
  let A := (univ : Finset (Fin n)).powersetCard a
  have he : codes n r i = (codes n r i).filter (fun z => rows z ∈ A ×ˢ A) := by
    symm
    refine filter_eq_self.mpr ?_
    intro z hz
    obtain ⟨p,s,hs,rfl⟩ := mem_codes.mp hz
    have h := row_sizes hi hs
    rw [rows_encode]
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,h.1⟩,
      mem_powersetCard.mpr ⟨subset_univ _,h.2⟩⟩
  rw [← codes_card n r i, ← codes_card a r i, he, ← sum_card_fiberwise_eq_card_filter]
  calc
    _ = ∑ _z ∈ A ×ˢ A, (codes a r i).card := by
      refine sum_congr rfl ?_
      rintro ⟨s,t⟩ h
      obtain ⟨hs,ht⟩ := mem_product.mp h
      exact Relabel.fiber_card ha hr i hi (mem_powersetCard.mp hs).2 (mem_powersetCard.mp ht).2
    _ = _ := by simp [A,card_powersetCard, pow_two]

end Virial.RandomMatching.Stein.Scalar
