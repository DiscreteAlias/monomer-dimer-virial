import Virial.RandomLiftForce

/-! Conditional probability of a prescribed edge and the correlation of
two disjoint prescriptions in a block model. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift
open Estimation Stein Forcing

variable {n r D : ℕ} {P : Law (Pairing n r)} {A w : ℝ}
  {u v : Stub n r → Fin D} {p : Pairing n r} {s t : EdgeSet n r} {x : Stub n r}

def free (v : Stub n r → Fin D) (p : Pairing n r) (s : EdgeSet n r) (x : Stub n r) :=
  (univ.filter fun y => v y = v (p x)) \ s.image p

def extend (p : Pairing n r) (s : EdgeSet n r) (x y : Stub n r) :=
  {q : Pairing n r | Fits (word p s) q ∧ q x = y}

theorem swap_extend (he : ∀ q, P.mass q = if ∀ a, v (q a) = u a then w else 0)
    (hx : x ∉ s) {y : Stub n r} (hy : y ∈ free v p s x) :
    eventMass P (extend p s x y) = eventMass P (extend p s x (p x)) := by
  let τ := Equiv.swap (p x) y
  have hpy : v y = v (p x) := (mem_filter.mp (mem_sdiff.mp hy).1).2
  have hv (a) : v (τ a) = v a := by
    by_cases ha : a = p x
    · rw [ha, Equiv.swap_apply_left,hpy]
    by_cases hb : a = y
    · rw [hb, Equiv.swap_apply_right,hpy]
    rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  let e : Equiv.Perm (Pairing n r) :=
    ⟨fun q => q.trans τ, fun q => q.trans τ.symm,
      by intro q; apply Equiv.ext; intro a; simp, by intro q; apply Equiv.ext; intro a; simp⟩
  have hs (q : Pairing n r) : P.mass (e q) = P.mass q := by
    rw [he,he q]
    simp only [show ∀ a, e q a = τ (q a) from fun _ => rfl,hv]
  have hf (a) (ha : a ∈ s) : τ (p a) = p a :=
    Equiv.swap_apply_of_ne_of_ne (fun h => hx (p.injective h ▸ ha))
      (fun h => (mem_sdiff.mp hy).2 (h ▸ mem_image_of_mem p ha))
  have hh (q) : e q ∈ extend p s x y ↔ q ∈ extend p s x (p x) := by
    simp only [extend,Set.mem_setOf_eq,word_fits_iff, show ∀ a, e q a = τ (q a) from fun _ => rfl]
    refine and_congr (forall_congr' fun a => forall_congr' fun ha => ?_) ?_
    · exact ⟨fun h => τ.injective (h.trans (hf a ha).symm),fun h => h ▸ hf a ha⟩
    · have hty : τ (p x) = y := Equiv.swap_apply_left ..
      rw [← hty,τ.injective.eq_iff]
  rw [eventMass,eventMass,tsum_fintype,tsum_fintype,← Equiv.sum_comp e]
  exact sum_congr rfl fun q _ => by simp only [Set.indicator,hh,hs]

def weight (P : Law (Pairing n r)) (p : Pairing n r) (s : EdgeSet n r) := prob P (word p s)

theorem weight_eq (P : Law (Pairing n r)) (p : Pairing n r) (s : EdgeSet n r) :
    weight P p s = eventMass P {q | Fits (word p s) q} := by
  simp [weight,prob,expectation,eventMass,tsum_fintype,Set.indicator]

theorem weight_step (he : ∀ q, P.mass q = if ∀ a, v (q a) = u a then w else 0)
    (hp : ∀ a, v (p a) = u a) (hx : x ∉ s) :
    (↑(free v p s x).card : ℝ) * weight P p (insert x s) = weight P p s := by
  have hi : {q | Fits (word p (insert x s)) q} = extend p s x (p x) := by
    ext q
    simp [word_fits_iff,extend,and_comm]
  have hw (y) (hy : y ∈ free v p s x) : eventMass P (extend p s x y) =
      weight P p (insert x s) := by
    rw [weight_eq,hi]
    exact swap_extend he hx hy
  rw [← nsmul_eq_mul,← sum_const, ← sum_congr rfl hw,weight_eq]
  simp only [eventMass,tsum_fintype]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  by_cases h : ∀ a, v (q a) = u a
  · by_cases hq : Fits (word p s) q
    · have hf : q x ∈ free v p s x := by
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(h x).trans (hp x).symm⟩,?_⟩
        intro hn
        obtain ⟨a,ha,he'⟩ := mem_image.mp hn
        exact hx (q.injective (((word_fits_iff _ _ _).mp hq a ha).trans he') ▸ ha)
      simp [Set.indicator,extend,hq,hf,sum_ite_eq]
    · simp [Set.indicator,extend,hq]
  · have hz : P.mass q = 0 := (he q).trans (if_neg h)
    simp [Set.indicator,hz]


theorem free_large (hA : 0 ≤ A) (hs : A * s.card ≤ (n:ℝ))
    (hb : ∀ y, 2*(n:ℝ) ≤ A * ((univ.filter fun z => v z = v y).card:ℝ))
    (x : Stub n r) (p : Pairing n r) : (n:ℝ) ≤ A * (free v p s x).card := by
  let B := univ.filter fun z => v z = v (p x)
  have hc : (B.card:ℝ) ≤ (free v p s x).card + (s.card:ℝ) := by
    have hh : B ⊆ free v p s x ∪ s.image p := by
      intro a ha
      by_cases h : a ∈ s.image p
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨ha,h⟩)
    have h := (card_le_card hh).trans (card_union_le _ _)
    rw [card_image_of_injective _ p.injective] at h
    exact_mod_cast h
  have ht : 2*(n:ℝ) ≤ A * B.card := hb (p x)
  linarith [mul_le_mul_of_nonneg_left hc hA]

theorem free_diff (p : Pairing n r) (v : Stub n r → Fin D) (x : Stub n r)
    (s t : EdgeSet n r) :
    ((free v p s x).card:ℝ) ≤ (free v p (s ∪ t) x).card + (t.card:ℝ) := by
  have hh : free v p s x ⊆ free v p (s ∪ t) x ∪ t.image p := by
    intro a ha
    by_cases h : a ∈ t.image p
    · exact mem_union_right _ h
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp ha
    exact mem_union_left _ (mem_sdiff.mpr ⟨h₁,by rw [image_union,mem_union]; tauto⟩)
  have h := (card_le_card hh).trans (card_union_le _ _)
  rw [card_image_of_injective _ p.injective] at h
  exact_mod_cast h


end Virial.RandomMatching.Inverse.Lift
