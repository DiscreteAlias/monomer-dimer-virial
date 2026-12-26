import Virial.Shear
import Virial.Symmetry

/-!
# Symmetry of the sheared two-coset placement

Simultaneous permutations of the two simplices commute with their exchange.
Their linear extensions therefore commute with the map used to stretch the
centers. Translations and midpoint inversions complete the action on sites.
-/

noncomputable section

namespace Virial.Crystal.Shear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} {q : Color n → E} {J : E ≃ₗᵢ[ℝ] E}

/-- A paired exchange of the simplices exists for every spanning Gram frame. -/
theorem swap_exists [FiniteDimensional ℝ E] (hq : Gram q)
    (hspan : Submodule.span ℝ (Set.range q) = ⊤) :
    ∃ J : E ≃ₗᵢ[ℝ] E, ∀ i, J (q i) = q (flip i) := by
  have hinv : Function.Involutive (flip (n := n)) := by
    intro i
    simp [flip]
  let σ : Equiv.Perm (Color n) := ⟨flip, flip, hinv, hinv⟩
  have hσ (i j : Color n) : (σ i).1 = (σ j).1 ↔ i.1 = j.1 := by
    change (!i.1) = (!j.1) ↔ i.1 = j.1
    simp
  exact color_isometry hq hspan σ hσ

private theorem paired_perm (i j : Color n) :
    ∃ σ : Equiv.Perm (Color n),
      (∀ x y, (σ x).1 = (σ y).1 ↔ x.1 = y.1) ∧
      (∀ x, σ (flip x) = flip (σ x)) ∧ σ i = j := by
  rcases i with ⟨b, k⟩
  rcases j with ⟨c, l⟩
  refine ⟨Equiv.prodCongr (Equiv.swap b c) (Equiv.swap k l), ?_, ?_, ?_⟩
  · intro x y
    exact (Equiv.swap b c).injective.eq_iff
  · rintro ⟨d, m⟩
    cases b <;> cases c <;> cases d <;> rfl
  · simp

private theorem commute_stretch (hspan : Submodule.span ℝ (Set.range q) = ⊤)
    (hJ : ∀ i, J (q i) = q (flip i)) (σ : Equiv.Perm (Color n))
    (hσ : ∀ i, σ (flip i) = flip (σ i)) (F : E ≃ₗᵢ[ℝ] E)
    (hF : ∀ i, F (q i) = q (σ i)) (x : E) :
    F (stretch J x) = stretch J (F x) := by
  have h : F (J x) = J (F x) := by
    obtain ⟨c, hc⟩ :=
      (Submodule.top_le_span_range_iff_forall_exists_fun ℝ (v := q)).mp hspan.ge x
    rw [← hc]
    simp only [map_sum, map_smul, hJ, hF, hσ]
  change F (p • x + s • J x) = p • F x + s • J (F x)
  rw [map_add, map_smul, map_smul, h]

variable [NeZero n]

private theorem permute_mapsTo (σ : Equiv.Perm (Color n)) (F : E ≃ₗᵢ[ℝ] E)
    (hF : ∀ i, F (q i) = q (σ i)) (hC : ∀ x, F (stretch J x) = stretch J (F x)) :
    Set.MapsTo F (Set.range (place q J)) (Set.range (place q J)) := by
  rintro _ ⟨⟨⟨x, hx⟩, b, i⟩, rfl⟩
  have hx' := permute_period σ F hF hx
  cases b
  · refine ⟨(⟨F x, hx'⟩, false, σ i), ?_⟩
    simp [place, raw, map_smul, hF, hC]
  · have hd := diff_mem q (σ (base n)) (base n)
    refine ⟨(⟨_, (period q).add_mem hx' hd⟩, true, σ i), ?_⟩
    simp [place, raw, map_smul, hF, hC, add_assoc]

private theorem permute_bijOn (σ : Equiv.Perm (Color n)) (F : E ≃ₗᵢ[ℝ] E)
    (hF : ∀ i, F (q i) = q (σ i)) (hC : ∀ x, F (stretch J x) = stretch J (F x)) :
    Set.BijOn F (Set.range (place q J)) (Set.range (place q J)) := by
  have hF' (i : Color n) : F.symm (q i) = q (σ.symm i) := by
    apply F.injective
    rw [F.apply_symm_apply, hF, σ.apply_symm_apply]
  have hC' (x : E) : F.symm (stretch J x) = stretch J (F.symm x) := by
    apply F.injective
    rw [F.apply_symm_apply, hC, F.apply_symm_apply]
  exact F.toIsometryEquiv.toEquiv.bijOn' (permute_mapsTo σ F hF hC)
    (permute_mapsTo σ.symm F.symm hF' hC')

/-- Send the black origin to the specified center, preserving its port labels. -/
private def move (J : E ≃ₗᵢ[ℝ] E) (t : period q) (b : Bool) : E ≃ᵢ E :=
  if b then IsometryEquiv.subLeft (stretch J ((t : E) + q (base n)))
  else IsometryEquiv.addLeft (stretch J (t : E))

private theorem move_place (J : E ≃ₗᵢ[ℝ] E) (t : period q) (b : Bool)
    (x : period q) (c : Bool) (i : Color n) :
    move J t b (place q J (x, c, i)) =
      place q J ((if b then t - x else t + x), (if b then !c else c), i) := by
  cases b <;> cases c <;> simp [move, place, raw] <;> abel

private theorem move_bijOn (J : E ≃ₗᵢ[ℝ] E) (t : period q) (b : Bool) :
    Set.BijOn (move J t b) (Set.range (place q J)) (Set.range (place q J)) := by
  have h (v : period q) (d : Bool) : Set.MapsTo (move J v d)
      (Set.range (place q J)) (Set.range (place q J)) := by
    rintro _ ⟨⟨x, c, i⟩, rfl⟩
    exact ⟨_, (move_place J v d x c i).symm⟩
  refine (move J t b).toEquiv.bijOn' (h t b) ?_
  change Set.MapsTo (move J t b).symm (Set.range (place q J)) (Set.range (place q J))
  cases b
  · simpa [move] using h (-t) false
  · intro y hy
    change -y + stretch J ((t : E) + q (base n)) ∈ Set.range (place q J)
    rw [add_comm, ← sub_eq_add_neg]
    exact h t true hy

private theorem from_origin (J : E ≃ₗᵢ[ℝ] E) (u : Site q) :
    ∃ f : E ≃ᵢ E, Set.BijOn f (Set.range (place q J)) (Set.range (place q J)) ∧
      f (a • q u.2.2) = place q J u := by
  obtain ⟨t, b, i⟩ := u
  refine ⟨move J t b, move_bijOn J t b, ?_⟩
  have h := move_place J t b 0 false i
  cases b <;> simpa [place, raw] using h

/-- The shear preserves transitivity under Euclidean isometries. -/
theorem transitive [FiniteDimensional ℝ E] (hq : Gram q)
    (hspan : Submodule.span ℝ (Set.range q) = ⊤) (hJ : ∀ i, J (q i) = q (flip i))
    (u v : Site q) :
    ∃ f : E ≃ᵢ E, Set.BijOn f (Set.range (place q J)) (Set.range (place q J)) ∧
      f (place q J u) = place q J v := by
  obtain ⟨f, hf, hu⟩ := from_origin J u
  obtain ⟨g, hg, hv⟩ := from_origin J v
  obtain ⟨σ, hσ, hc, hij⟩ := paired_perm u.2.2 v.2.2
  obtain ⟨F, hF⟩ := color_isometry hq hspan σ hσ
  have hC := commute_stretch hspan hJ σ hc F hF
  have hf' : Set.BijOn f.symm (Set.range (place q J)) (Set.range (place q J)) :=
    (Equiv.bijOn_symm (e := f.toEquiv)).mpr hf
  refine ⟨(f.symm.trans F.toIsometryEquiv).trans g,
    hg.comp ((permute_bijOn σ F hF hC).comp hf'), ?_⟩
  rw [IsometryEquiv.trans_apply, IsometryEquiv.trans_apply, ← hu, f.symm_apply_apply, ← hv]
  change g (F (a • q u.2.2)) = g (a • q v.2.2)
  rw [map_smul, hF, hij]

end Virial.Crystal.Shear
