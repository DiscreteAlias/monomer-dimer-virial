import Virial.Crystal
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Abel
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Euclidean symmetries of the two-coset placement

The spanning colors can have relations. Equal Gram entries allow us to
extend a color permutation to an orthogonal map even in this case. On
white centers its action changes the chosen coset representative by a
period. Midpoint inversion interchanges the two cosets.
-/

noncomputable section
open scoped InnerProductSpace

namespace Virial.Crystal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} {q : Color n → E}

/-- Simultaneously permute the two labels and, if needed, exchange the halves. -/
theorem color_perm (i j : Color n) :
    ∃ σ : Equiv.Perm (Color n),
      (∀ a b, (σ a).1 = (σ b).1 ↔ a.1 = b.1) ∧ σ i = j := by
  refine ⟨Equiv.prodCongr (Equiv.swap i.1 j.1) (Equiv.swap i.2 j.2), ?_, ?_⟩
  · intro a b
    exact (Equiv.swap i.1 j.1).injective.eq_iff
  · rcases i with ⟨a, k⟩
    rcases j with ⟨b, l⟩
    simp

/-- A permutation preserving the half relation acts by an ambient linear isometry. -/
theorem color_isometry [FiniteDimensional ℝ E] (hq : Gram q)
    (hspan : Submodule.span ℝ (Set.range q) = ⊤)
    (σ : Equiv.Perm (Color n))
    (hσ : ∀ i j, (σ i).1 = (σ j).1 ↔ i.1 = j.1) :
    ∃ F : E ≃ₗᵢ[ℝ] E, ∀ i, F (q i) = q (σ i) := by
  have hg (i j : Color n) : ⟪q (σ i), q (σ j)⟫_ℝ = ⟪q i, q j⟫_ℝ := by
    simp only [hq (σ i) (σ j), hq i j, σ.injective.eq_iff, hσ]
  have reprs := (Submodule.top_le_span_range_iff_forall_exists_fun ℝ (v := q)).mp hspan.ge
  let c := fun x => Classical.choose (reprs x)
  have hc (x : E) : ∑ i, c x i • q i = x := Classical.choose_spec (reprs x)
  let f : E → E := fun x => ∑ i, c x i • q (σ i)
  -- Testing against the permuted spanning family removes any choice of coordinates.
  have test (x : E) (i : Color n) : ⟪f x, q (σ i)⟫_ℝ = ⟪x, q i⟫_ℝ := by
    calc
      _ = ⟪∑ j, c x j • q j, q i⟫_ℝ := by
        simp only [f, sum_inner, real_inner_smul_left, hg]
      _ = _ := by rw [hc]
  have det {x y : E} (h : ∀ i, ⟪x, q (σ i)⟫_ℝ = ⟪y, q (σ i)⟫_ℝ) : x = y := by
    have h' (i : Color n) : ⟪x, q i⟫_ℝ = ⟪y, q i⟫_ℝ := by
      simpa only [σ.apply_symm_apply] using h (σ.symm i)
    apply ext_inner_right ℝ
    intro z
    rw [← hc z]
    simp only [inner_sum, real_inner_smul_right, h']
  let F : E →ₗ[ℝ] E :=
    { toFun := f
      map_add' := by
        intro x y
        apply det
        intro i
        simp only [inner_add_left, test]
      map_smul' := by
        intro r x
        change f (r • x) = r • f x
        apply det
        intro i
        simp only [real_inner_smul_left, test] }
  have hF (i : Color n) : F (q i) = q (σ i) :=
    det fun j => (test (q i) j).trans (hg i j).symm
  have htest (x : E) (i : Color n) : ⟪F x, q (σ i)⟫_ℝ = ⟪x, q i⟫_ℝ := test x i
  have hin (x y : E) : ⟪F x, F y⟫_ℝ = ⟪x, y⟫_ℝ := by
    rw [← hc y]
    simp only [map_sum, map_smul, hF, inner_sum, real_inner_smul_right, htest]
  let L := F.isometryOfInner hin
  have hsurj : Function.Surjective L :=
    LinearMap.surjective_of_injective (f := F) L.injective
  exact ⟨LinearIsometryEquiv.ofSurjective L hsurj, hF⟩

/-- An orthogonal permutation of the colors carries periods to periods. -/
theorem permute_period (σ : Equiv.Perm (Color n)) (F : E ≃ₗᵢ[ℝ] E)
    (hF : ∀ i, F (q i) = q (σ i)) {x : E} (hx : x ∈ period q) :
    F x ∈ period q := by
  unfold period at hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨⟨i, j⟩, rfl⟩
    simpa only [map_sub, hF] using diff_mem q (σ i) (σ j)
  | zero => rw [map_zero]; exact (period q).zero_mem
  | add x y _ _ ihx ihy => rw [map_add]; exact (period q).add_mem ihx ihy
  | neg x _ ih => rw [map_neg]; exact (period q).neg_mem ih

variable [NeZero n]

omit [InnerProductSpace ℝ E] in
private theorem bijOn_of_inverse (f : E ≃ᵢ E) {S : Set E}
    (h : Set.MapsTo f S S) (k : Set.MapsTo f.symm S S) : Set.BijOn f S S :=
  ⟨h, f.injective.injOn, fun y hy => ⟨f.symm y, k hy, f.apply_symm_apply y⟩⟩

private theorem permute_mapsTo (σ : Equiv.Perm (Color n)) (F : E ≃ₗᵢ[ℝ] E)
    (hF : ∀ i, F (q i) = q (σ i)) :
    Set.MapsTo F (Set.range (place q)) (Set.range (place q)) := by
  rintro _ ⟨⟨⟨x, hx⟩, b, i⟩, rfl⟩
  have hx' := permute_period σ F hF hx
  cases b
  · refine ⟨(⟨F x, hx'⟩, false, σ i), ?_⟩
    simp [place, raw, map_smul, hF]
  · have hd := diff_mem q (σ (base n)) (base n)
    refine ⟨(⟨_, (period q).add_mem hx' hd⟩, true, σ i), ?_⟩
    simp [place, raw, map_smul, hF, add_assoc]

theorem permute_bijOn (σ : Equiv.Perm (Color n)) (F : E ≃ₗᵢ[ℝ] E)
    (hF : ∀ i, F (q i) = q (σ i)) :
    Set.BijOn F (Set.range (place q)) (Set.range (place q)) := by
  refine bijOn_of_inverse F.toIsometryEquiv (permute_mapsTo σ F hF)
    (permute_mapsTo σ.symm F.symm ?_)
  intro i
  apply F.injective
  rw [F.apply_symm_apply, hF, σ.apply_symm_apply]

/-- Translation by a physical period. -/
def periodShift (q : Color n → E) (z : period q) : E ≃ᵢ E :=
  IsometryEquiv.addLeft ((1 + Real.sqrt 2) • (z : E))

theorem periodShift_place (z x : period q) (b : Bool) (i : Color n) :
    periodShift q z (place q (x, b, i)) = place q (z + x, b, i) := by
  simp [periodShift, place, raw, smul_add, add_assoc]

theorem periodShift_bijOn (z : period q) :
    Set.BijOn (periodShift q z) (Set.range (place q)) (Set.range (place q)) := by
  have h (t : period q) : Set.MapsTo (periodShift q t)
      (Set.range (place q)) (Set.range (place q)) := by
    rintro _ ⟨⟨x, b, i⟩, rfl⟩
    exact ⟨(t + x, b, i), (periodShift_place t x b i).symm⟩
  refine bijOn_of_inverse _ (h z) ?_
  simpa only [periodShift, IsometryEquiv.addLeft_symm, AddSubgroup.coe_neg, smul_neg]
    using h (-z)

/-- Inversion about the midpoint of the black and white reference centers. -/
def midpointInv (q : Color n → E) : E ≃ᵢ E :=
  IsometryEquiv.subLeft ((1 + Real.sqrt 2) • q (base n))

theorem midpointInv_place (x : period q) (b : Bool) (i : Color n) :
    midpointInv q (place q (x, b, i)) = place q (-x, !b, i) := by
  cases b <;> simp [midpointInv, place, raw, smul_add] <;> abel

theorem midpointInv_bijOn (q : Color n → E) :
    Set.BijOn (midpointInv q) (Set.range (place q)) (Set.range (place q)) := by
  have h : Set.MapsTo (midpointInv q) (Set.range (place q)) (Set.range (place q)) := by
    rintro _ ⟨⟨x, b, i⟩, rfl⟩
    exact ⟨(-x, !b, i), (midpointInv_place x b i).symm⟩
  refine bijOn_of_inverse _ h ?_
  intro y hy
  change -y + (1 + Real.sqrt 2) • q (base n) ∈ Set.range (place q)
  rw [add_comm, ← sub_eq_add_neg]
  exact h hy

private theorem to_black_origin (u : Site q) :
    ∃ f : E ≃ᵢ E, Set.BijOn f (Set.range (place q)) (Set.range (place q)) ∧
      f (place q u) = place q (0, false, u.2.2) := by
  obtain ⟨x, b, i⟩ := u
  cases b
  · refine ⟨periodShift q (-x), periodShift_bijOn _, ?_⟩
    simp only [periodShift_place, neg_add_cancel]
  · refine ⟨(periodShift q (-x)).trans (midpointInv q),
      (midpointInv_bijOn q).comp (periodShift_bijOn _), ?_⟩
    simp only [IsometryEquiv.trans_apply, periodShift_place, neg_add_cancel,
      midpointInv_place, neg_zero, Bool.not_true]

/-- The Euclidean symmetries preserving the whole point set act transitively. -/
theorem transitive [FiniteDimensional ℝ E] (hq : Gram q)
    (hspan : Submodule.span ℝ (Set.range q) = ⊤) (u v : Site q) :
    ∃ f : E ≃ᵢ E, Set.BijOn f (Set.range (place q)) (Set.range (place q)) ∧
      f (place q u) = place q v := by
  obtain ⟨f, hf, hu⟩ := to_black_origin u
  obtain ⟨g, hg, hv⟩ := to_black_origin v
  obtain ⟨σ, hσ, hij⟩ := color_perm u.2.2 v.2.2
  obtain ⟨F, hF⟩ := color_isometry hq hspan σ hσ
  have hg' : Set.BijOn g.symm (Set.range (place q)) (Set.range (place q)) :=
    (Equiv.bijOn_symm (e := g.toEquiv)).mpr hg
  refine ⟨(f.trans F.toIsometryEquiv).trans g.symm,
    hg'.comp ((permute_bijOn σ F hF).comp hf), ?_⟩
  rw [IsometryEquiv.trans_apply, IsometryEquiv.trans_apply, hu, g.symm_apply_eq, hv]
  simp [place, raw, map_smul, hF, hij]

end Virial.Crystal
