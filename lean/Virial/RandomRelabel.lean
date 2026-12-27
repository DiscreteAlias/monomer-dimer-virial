import Virial.RandomLogTransfer

/-!
# Exchanging restrictions of permutations

For disjoint input sets S,T we exchange the two output lists over T.
When the second output list avoids the first image of S, this preserves
the first list over S. The construction handles overlapping output lists.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Relabel

variable {α : Type*} [DecidableEq α]

private def Fits (t : Finset α) (p q e : Equiv.Perm α) : Prop :=
  (∀ x ∈ t, e (p x) = q x) ∧ (∀ z, z ∉ t.image p → z ∉ t.image q → e z = z)

private theorem extend (t : Finset α) (p q : Equiv.Perm α) :
    ∃ e, Fits t p q e := by
  induction t using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _, by simp [Fits]⟩
  | @insert a t ha ih =>
    obtain ⟨e,h,h'⟩ := ih
    refine ⟨e.trans (Equiv.swap (e (p a)) (q a)), ?_, ?_⟩
    · intro x hx
      rw [Equiv.trans_apply]
      rcases mem_insert.mp hx with rfl|hxt
      · exact Equiv.swap_apply_left _ _
      have hxa : x ≠ a := by intro hxa; exact ha (hxa ▸ hxt)
      rw [Equiv.swap_apply_of_ne_of_ne (e.injective.ne (p.injective.ne hxa))
        (by rw [h x hxt]; exact q.injective.ne hxa)]
      exact h x hxt
    · intro z hz hz'
      rw [image_insert, mem_insert, not_or] at hz hz'
      have hne : e z ≠ e (p a) := e.injective.ne hz.1
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne
        (by rw [h' z hz.2 hz'.2]; exact hz'.1), h' z hz.2 hz'.2]

private def relabel (t : Finset α) (p q : Equiv.Perm α) : Equiv.Perm α :=
  Classical.choose (extend t p q)

private theorem fits_relabel (t : Finset α) (p q : Equiv.Perm α) :
    Fits t p q (relabel t p q) :=
  Classical.choose_spec (extend t p q)

private theorem relabel_congr (t : Finset α) {p q u v : Equiv.Perm α}
    (h : ∀ x ∈ t, p x = u x) (g : ∀ x ∈ t, q x = v x) :
    relabel t p q = relabel t u v := by
  have hp : t.image p = t.image u := image_congr h
  have hq : t.image q = t.image v := image_congr g
  have he : Fits t p q = Fits t u v := by
    funext e
    apply propext
    unfold Fits
    rw [hp,hq]
    exact and_congr (forall_congr' fun x => forall_congr' fun hx => by rw [h x hx,g x hx]) Iff.rfl
  unfold relabel
  generalize_proofs h₁ h₂
  revert h₁ h₂
  rw [he]
  intros
  rfl

private def changeOut (t : Finset α) (b : Bool) (p q : Equiv.Perm α) : Equiv.Perm α :=
  if b then relabel t p q else (relabel t q p).symm

private theorem change_fits (t : Finset α) (b : Bool) (p q : Equiv.Perm α) :
    Fits t p q (changeOut t b p q) := by
  cases b
  · obtain ⟨h,g⟩ := fits_relabel t q p
    exact ⟨fun x hx => (relabel t q p).symm_apply_eq.mpr (h x hx).symm,
      fun z hp hq => (relabel t q p).symm_apply_eq.mpr (g z hq hp).symm⟩
  · exact fits_relabel t p q

private def shift (t : Finset α) (b : Bool) (u : Equiv.Perm α × Equiv.Perm α) :
    Equiv.Perm α × Equiv.Perm α :=
  let e := changeOut t b u.1 u.2
  (u.1.trans e, u.2.trans e.symm)

private theorem shift_invert (t : Finset α) (b : Bool) (u : Equiv.Perm α × Equiv.Perm α) :
    shift t (!b) (shift t b u) = u := by
  rcases u with ⟨p,q⟩
  let e := changeOut t b p q
  have h : ∀ x ∈ t, (p.trans e) x = q x := (change_fits t b p q).1
  have g : ∀ x ∈ t, (q.trans e.symm) x = p x :=
    fun x hx => e.symm_apply_eq.mpr (h x hx).symm
  have he : changeOut t (!b) (p.trans e) (q.trans e.symm) = e.symm := by
    cases b
    · simp only [e, changeOut, Bool.not_false, if_true, Bool.false_eq_true, if_false,
        Equiv.symm_symm]
      exact relabel_congr t h g
    · change (relabel t (q.trans e.symm) (p.trans e)).symm = (relabel t p q).symm
      rw [relabel_congr t g h]
  change ((p.trans e).trans (changeOut t (!b) (p.trans e) (q.trans e.symm)),
    (q.trans e.symm).trans (changeOut t (!b) (p.trans e) (q.trans e.symm)).symm) = _
  rw [he]
  apply Prod.ext <;> apply Equiv.ext <;> intro x <;> simp

end Virial.RandomMatching.Relabel

namespace Virial.RandomMatching.Relabel
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Decouple observables on disjoint domains, retaining the exact
indicator for the output collision that is excluded. -/
theorem exchange {s t : Finset α} (hst : Disjoint s t)
    (F G : Equiv.Perm α → ℝ)
    (hf : ∀ p q : Equiv.Perm α, (∀ x ∈ s, p x = q x) → F p = F q)
    (hg : ∀ p q : Equiv.Perm α, (∀ x ∈ t, p x = q x) → G p = G q) :
    (∑ p : Equiv.Perm α, ∑ q : Equiv.Perm α, if Disjoint (s.image p) (t.image q) then F p * G q else 0) =
    (∑ p : Equiv.Perm α, ∑ q : Equiv.Perm α, if Disjoint (s.image p) (t.image q) then F p * G p else 0) := by
  classical
  let D (v : Equiv.Perm α × Equiv.Perm α) := Disjoint (s.image v.1) (t.image v.2)
  have ok (b : Bool) (u : Equiv.Perm α × Equiv.Perm α) (hu : D u) :
      ∀ x ∈ s, (shift t b u).1 x = u.1 x := by
    intro x hx
    apply (change_fits t b u.1 u.2).2
    · intro h
      obtain ⟨y,hy,hyx⟩ := mem_image.mp h
      exact disjoint_left.mp hst hx (u.1.injective hyx ▸ hy)
    · exact disjoint_left.mp hu (mem_image_of_mem _ hx)
  have ok' (b : Bool) (u : Equiv.Perm α × Equiv.Perm α) (hu : D u) :
      D (shift t b u) := by
    have hx : s.image (shift t b u).1 = s.image u.1 := image_congr (ok b u hu)
    have hy : t.image (shift t b u).2 = t.image u.1 := by
      refine image_congr fun x h => ?_
      exact (changeOut t b u.1 u.2).symm_apply_eq.mpr ((change_fits t b u.1 u.2).1 x h).symm
    unfold D
    rw [hx,hy]
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,hxy⟩ := mem_image.mp hz'
    exact disjoint_left.mp hst hx (u.1.injective hxy ▸ hy)
  have iffD (u : Equiv.Perm α × Equiv.Perm α) : D (shift t true u) ↔ D u :=
    ⟨fun h => by
        have hh := ok' false (shift t true u) h
        rw [show shift t false (shift t true u) = u from shift_invert t true u] at hh
        exact hh, ok' true u⟩
  let E : Equiv.Perm (Equiv.Perm α × Equiv.Perm α) :=
    ⟨shift t true, shift t false, shift_invert t true, shift_invert t false⟩
  let a (v : Equiv.Perm α × Equiv.Perm α) := if D v then F v.1 * G v.2 else 0
  let b (v : Equiv.Perm α × Equiv.Perm α) := if D v then F v.1 * G v.1 else 0
  have h (v) : a v = b (E v) := by
    change a v = b (shift t true v)
    unfold a b
    simp only [iffD v]
    by_cases hv : D v
    · rw [if_pos hv, if_pos hv, hf _ _ (ok true v hv)]
      exact congrArg (F v.1 * ·) (hg _ _ (change_fits t true v.1 v.2).1).symm
    · rw [if_neg hv, if_neg hv]
  have he : ∑ v, a v = ∑ v, b v := (sum_congr rfl fun v _ => h v).trans (Equiv.sum_comp E b)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  exact he

end Virial.RandomMatching.Relabel
