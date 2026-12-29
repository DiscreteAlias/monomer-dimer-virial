import Virial.RandomNoiseIndependent
import Virial.RandomNoiseSampling

/-!
# An exact probability for a labelled edge prescription after rematching

For a fixed deletion set and an initial pairing, every prescribed old
edge off the mask must agree. On the mask, both endpoints must be
exposed. No restriction is imposed against restoring a deleted edge.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle
open Inverse.Estimation Inverse.Lift Inverse.Noise Stein Forcing

variable {n d : ℕ} {p q z : Pairing n d} {D s : EdgeSet n d}

def code (D : EdgeSet n d) (x : Inverse.Stub n d) :=
  Fintype.equivFin (Option (Inverse.Stub n d)) (exposed D x)

def back (D : EdgeSet n d) (p : Pairing n d) (y : Inverse.Stub n d) := code D (p.symm y)

def maskOK (D : EdgeSet n d) (p q : Pairing n d) (s : EdgeSet n d) :=
  ∀ x ∈ s, back D p (q x) = code D x

theorem mask_iff :
    maskOK D p q s ↔
      (∀ x ∈ s \ D, q x = p x) ∧ (∀ x ∈ s ∩ D, p.symm (q x) ∈ D) := by
  simp only [maskOK,back,code,(Fintype.equivFin (Option (Inverse.Stub n d))).injective.eq_iff,exposed]
  constructor
  · intro h
    constructor
    · intro x hx
      obtain ⟨hs,hd⟩ := mem_sdiff.mp hx
      have he := h x hs
      rw [if_neg hd] at he
      split at he
      · contradiction
      · exact p.symm.injective (by rw [p.symm_apply_apply,Option.some.inj he])
    · intro x hx
      obtain ⟨hs,hd⟩ := mem_inter.mp hx
      have he := h x hs
      rw [if_pos hd] at he
      split at he
      · assumption
      · contradiction
  · rintro ⟨h1,h2⟩ x hx
    by_cases h : x ∈ D
    · rw [if_pos h,if_pos (h2 _ (mem_inter.mpr ⟨hx,h⟩))]
    · rw [h1 _ (mem_sdiff.mpr ⟨hx,h⟩),p.symm_apply_apply]

theorem flat_mask (D : EdgeSet n d) (p z : Pairing n d) :
    (rematch D p).mass z =
      if ∀ x, back D p (z x) = code D x then ((Inverse.Noise.fiber (exposed D) p).card:ℝ)⁻¹
      else 0 := by
  have he : z ∈ Inverse.Noise.fiber (exposed D) p ↔ ∀ x, back D p (z x) = code D x := by
    rw [mem_fiber]
    simp only [back,code,(Fintype.equivFin (Option (Inverse.Stub n d))).injective.eq_iff]
    exact ⟨fun h x => by simpa using (h (z x)).symm,
      fun h y => by simpa using (h (z.symm y)).symm⟩
  simp only [rematch,scatter,Inverse.Noise.uniform,he]

theorem mask_free (hz : ∀ x, back D p (z x) = code D x)
    (hs : s ⊆ D) {x : Inverse.Stub n d} (hx : x ∈ D) :
    (free (back D p) z s x).card = D.card - s.card := by
  have he : (univ.filter fun y => back D p y = back D p (z x)) = D.image z := by
    ext y
    obtain ⟨a,rfl⟩ := z.surjective y
    simp [hz,code,exposed,hx,z.injective.eq_iff]
  rw [free,he,card_sdiff_of_subset (image_mono _ hs),
    card_image_of_injective _ z.injective,card_image_of_injective _ z.injective]

theorem exposed_prescription (hz : ∀ x, back D p (z x) = code D x) (hs : s ⊆ D) :
    (D.card.descFactorial s.card : ℝ) * Inverse.Lift.weight (rematch D p) z s = 1 := by
  induction s using Finset.induction_on with
  | empty => simp [Inverse.Lift.weight,prob,expectation,word_fits_iff,total]
  | @insert x s hx ih =>
    have hxD := hs (mem_insert_self x s)
    have hsD : s ⊆ D := (subset_insert x s).trans hs
    have step := weight_step (flat_mask D p) hz hx
    rw [mask_free hz hsD hxD] at step
    rw [card_insert_of_notMem hx,Nat.descFactorial_succ,Nat.cast_mul,mul_comm
      ((↑(D.card - s.card)):ℝ),mul_assoc,step,ih hsD]

theorem rematch_probability (D : EdgeSet n d) (p q : Pairing n d) (s : EdgeSet n d) :
    Inverse.Lift.weight (rematch D p) q s =
      if maskOK D p q s then (D.card.descFactorial (s ∩ D).card : ℝ)⁻¹ else 0 := by
  by_cases hc : maskOK D p q s
  · rw [if_pos hc]
    have ht : (types (code D) (back D p)).Nonempty :=
      ⟨p,typed.mpr fun x => by simp [back]⟩
    obtain ⟨z,hz,hf⟩ := realize_typed ht (fun i : ↥s => i.val) (fun i => q i.val)
      Subtype.val_injective (q.injective.comp Subtype.val_injective)
      (fun i => (hc i.val i.property).symm)
    have he : Inverse.Lift.weight (rematch D p) q s =
        Inverse.Lift.weight (rematch D p) z (s ∩ D) := by
      refine sum_congr rfl fun w _ => ?_
      dsimp only
      by_cases hw : (rematch D p).mass w = 0
      · simp [hw]
      have ha := (rematch_support D p w).mp (lt_of_le_of_ne (Law.nonneg _ _) (Ne.symm hw))
      have he : Fits (word q s) w ↔ Fits (word z (s ∩ D)) w := by
        rw [word_fits_iff,word_fits_iff]
        constructor
        · intro h x hx
          have hxs := (mem_inter.mp hx).1
          exact (h x hxs).trans (hf ⟨x,hxs⟩).symm
        · intro h x hx
          by_cases hd : x ∈ D
          · exact (h x (mem_inter.mpr ⟨hx,hd⟩)).trans (hf ⟨x,hx⟩)
          · exact (ha x hd).trans ((mask_iff.mp hc).1 _ (mem_sdiff.mpr ⟨hx,hd⟩)).symm
      simp only [he]
    rw [he]
    have h := exposed_prescription hz (show s ∩ D ⊆ D from inter_subset_right)
    have hn : (D.card.descFactorial (s ∩ D).card : ℝ) ≠ 0 := by
      intro he'
      rw [he',zero_mul] at h
      exact zero_ne_one h
    apply mul_left_cancel₀ hn
    rw [h,mul_inv_cancel₀ hn]
  · rw [if_neg hc]
    apply sum_eq_zero
    intro w _
    by_cases ht : ∀ x, back D p (w x) = code D x
    · have h : ¬ Fits (word q s) w := by
        intro hh
        exact hc fun x hx => by rw [← (word_fits_iff _ _ _).mp hh x hx,ht x]
      exact mul_eq_zero_of_right _ (if_neg h)
    · exact mul_eq_zero_of_left ((flat_mask D p w).trans (if_neg ht)) _

theorem raw_probability (P : Law (Pairing n d)) (m : ℕ) (hm : m ≤ n*d)
    (q : Pairing n d) (s : EdgeSet n d) :
    Inverse.Lift.weight (raw P m hm) q s =
    expectation (deletions n d m hm) fun D => expectation P fun p =>
      if maskOK D p q s then (m.descFactorial (s ∩ D).card : ℝ)⁻¹ else 0 := by
  rw [weight_eq,raw,mix_event]
  refine sum_congr rfl fun D _ => ?_
  by_cases h : (deletions n d m hm).mass D = 0
  · simp [h]
  dsimp only
  rw [mix_event]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  dsimp only
  rw [← weight_eq,rematch_probability,deletion_size h]

end Virial.RandomMatching.Bicycle
