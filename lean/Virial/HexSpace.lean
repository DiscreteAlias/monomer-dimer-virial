import Virial.Hex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Group.AddTorsor
import Mathlib.Tactic.FinCases

/-!
# The Eisenstein embedding in six real dimensions

Each plane sends (a,b) to (a + bω) / √2 in Cartesian coordinates.
The directions (1,0) and (1,2) in each of the three planes give six
orthogonal markers. Comparing inner products against them extends any
distance-preserving map of triples to an ambient Euclidean isometry.
-/

noncomputable section
open scoped InnerProductSpace

namespace Virial.Hex

private def horizontal : Plane →+ ℝ where
  toFun p := Real.sqrt (1 / 8) * (2 * (p.1 : ℝ) - (p.2 : ℝ))
  map_zero' := by simp
  map_add' := by intro u v; simp; ring

private def vertical : Plane →+ ℝ where
  toFun p := Real.sqrt (3 / 8) * (p.2 : ℝ)
  map_zero' := by simp
  map_add' := by intro u v; simp [mul_add]

/-- Real coordinates, normalized so that a contact has length one. -/
def embed : Triple →+ Space where
  toFun z := !₂[horizontal z.1, vertical z.1, horizontal z.2.1,
    vertical z.2.1, horizontal z.2.2, vertical z.2.2]
  map_zero' := by
    simp only [Prod.fst_zero, Prod.snd_zero, map_zero]
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  map_add' := by
    intro u v
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl

private theorem plane_norm (u : Plane) :
    horizontal u ^ 2 + vertical u ^ 2 = (sq u : ℝ) / 2 := by
  change (Real.sqrt (1 / 8) * (2 * (u.1 : ℝ) - (u.2 : ℝ))) ^ 2 +
    (Real.sqrt (3 / 8) * (u.2 : ℝ)) ^ 2 = _
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 8),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 8)]
  simp only [Hex.sq, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow]
  ring

theorem norm_embed (z : Triple) : ‖embed z‖ ^ 2 = (energy z : ℝ) / 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_six]
  change ‖horizontal z.1‖ ^ 2 + ‖vertical z.1‖ ^ 2 + ‖horizontal z.2.1‖ ^ 2 +
    ‖vertical z.2.1‖ ^ 2 + ‖horizontal z.2.2‖ ^ 2 + ‖vertical z.2.2‖ ^ 2 = _
  simp only [Real.norm_eq_abs, sq_abs, energy, Int.cast_add]
  linarith only [plane_norm z.1, plane_norm z.2.1, plane_norm z.2.2]

theorem dist_sq (z w : Triple) :
    dist (embed z) (embed w) ^ 2 = (energy (z - w) : ℝ) / 2 := by
  rw [dist_eq_norm, ← map_sub, norm_embed]

private theorem plane_pos (u : Plane) : 0 ≤ sq u ∧ (sq u = 0 → u = 0) := by
  have h : u.1 ^ 2 + u.2 ^ 2 ≤ 2 * sq u := by
    unfold Hex.sq
    linarith only [sq_nonneg (u.1 - u.2)]
  constructor
  · linarith only [h, sq_nonneg u.1, sq_nonneg u.2]
  · intro hu
    apply Prod.ext
    · change u.1 = 0
      apply sq_eq_zero_iff.mp
      linarith only [hu, h, sq_nonneg u.1, sq_nonneg u.2]
    · change u.2 = 0
      apply sq_eq_zero_iff.mp
      linarith only [hu, h, sq_nonneg u.1, sq_nonneg u.2]

private theorem energy_zero_imp (z : Triple) (h : energy z = 0) : z = 0 := by
  obtain ⟨a, ha⟩ := plane_pos z.1
  obtain ⟨b, hb⟩ := plane_pos z.2.1
  obtain ⟨c, hc⟩ := plane_pos z.2.2
  unfold energy at h
  exact Prod.ext (ha (by omega)) (Prod.ext (hb (by omega)) (hc (by omega)))

theorem injective_embed : Function.Injective embed := by
  intro z w h
  have hd := dist_sq z w
  rw [h, dist_self] at hd
  have he : (energy (z - w) : ℝ) = 0 := by linarith only [hd]
  exact sub_eq_zero.mp (energy_zero_imp _ (by exact_mod_cast he))

def Matches (u : Triple → Space) : Prop :=
  ∀ z w, ⟪u z, u w⟫_ℝ =
    ((energy z : ℝ) + (energy w : ℝ) - (energy (z - w) : ℝ)) / 4

private theorem matches_of_norm (u : Triple → Space) (hu : u 0 = 0)
    (hd : ∀ z w, ‖u z - u w‖ ^ 2 = (energy (z - w) : ℝ) / 2) : Matches u := by
  have h (z : Triple) : ‖u z‖ ^ 2 = (energy z : ℝ) / 2 := by
    simpa only [hu, sub_zero] using hd z 0
  intro z w
  have e := hd z w
  rw [norm_sub_sq_real, h, h] at e
  linarith only [e]

theorem matches_embed : Matches embed :=
  matches_of_norm embed (map_zero _) fun z w => by
    rw [← dist_eq_norm, dist_sq]

private def marker : Fin 6 → Triple :=
  ![((1,0),0,0), ((1,2),0,0), (0,(1,0),0), (0,(1,2),0),
    (0,0,(1,0)), (0,0,(1,2))]

private theorem marker_basis (u : Triple → Space) (hu : Matches u) :
    ∃ b : Module.Basis (Fin 6) ℝ Space, ∀ i, b i = u (marker i) := by
  have hp : ∀ i, 0 < energy (marker i) := by decide
  have hd : ∀ i j, i ≠ j →
      energy (marker i - marker j) = energy (marker i) + energy (marker j) := by decide
  have hlin : LinearIndependent ℝ (fun i => u (marker i)) := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i hi
      have h := hu (marker i) (marker i)
      rw [hi, inner_zero_left, sub_self, show energy 0 = 0 by decide, Int.cast_zero] at h
      have h' : (0 : ℝ) < energy (marker i) := by exact_mod_cast hp i
      linarith only [h, h']
    · intro i j hij
      rw [hu (marker i) (marker j), hd i j hij, Int.cast_add, sub_self, zero_div]
  have hcard : Fintype.card (Fin 6) = Module.finrank ℝ Space := by simp [Space]
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hlin hcard, ?_⟩
  exact fun i => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin hcard) i

/-- The three Eisenstein planes span the whole ambient space over ℝ. -/
theorem span_embed : Submodule.span ℝ (Set.range embed) = ⊤ := by
  obtain ⟨b, hb⟩ := marker_basis embed matches_embed
  apply top_unique
  rw [← b.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨marker i, (hb i).symm⟩

private theorem linear_extension (u : Triple → Space) (hu : Matches u) :
    ∃ L : Space ≃ₗᵢ[ℝ] Space, ∀ z, L (embed z) = u z := by
  obtain ⟨b, hb⟩ := marker_basis embed matches_embed
  obtain ⟨c, hc⟩ := marker_basis u hu
  let L := b.equiv c (Equiv.refl _)
  have hL (i : Fin 6) : L (b i) = c i := by simp [L]
  have hp (x : Space) (z : Triple) : ⟪L x, u z⟫_ℝ = ⟪x, embed z⟫_ℝ := by
    rw [← b.sum_repr x]
    simp only [map_sum, map_smul, sum_inner, real_inner_smul_left, hL]
    have he := matches_embed
    unfold Matches at hu he
    simp only [hb, hc, hu, he]
  have hi (x y : Space) : ⟪L x, L y⟫_ℝ = ⟪x, y⟫_ℝ := by
    rw [← b.sum_repr y]
    simp only [map_sum, map_smul, inner_sum, real_inner_smul_right, hL]
    simp only [hb, hc, hp]
  refine ⟨L.isometryOfInner hi, ?_⟩
  intro z
  apply ext_inner_left ℝ
  intro y
  obtain ⟨x, rfl⟩ := L.surjective y
  exact (hi x (embed z)).trans (hp x z).symm

theorem extend_linear (f : Triple → Triple)
    (hf : ∀ z w, energy (f z - f w) = energy (z - w)) (hz : f 0 = 0) :
    ∃ L : Space ≃ₗᵢ[ℝ] Space, ∀ z, L (embed z) = embed (f z) := by
  apply linear_extension (fun z => embed (f z))
  apply matches_of_norm
  · rw [hz, map_zero]
  · intro z w
    rw [← dist_eq_norm, dist_sq, hf]

/-- Center a symmetry at the origin, extend it linearly, then restore the translation. -/
theorem extend (f : Triple → Triple)
    (hf : ∀ z w, energy (f z - f w) = energy (z - w)) :
    ∃ g : Space ≃ᵢ Space, ∀ z, g (embed z) = embed (f z) := by
  let u := fun z => embed (f z) - embed (f 0)
  have hu : Matches u := by
    apply matches_of_norm u (sub_self _)
    intro z w
    unfold u
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, dist_sq, hf]
  obtain ⟨L, hL⟩ := linear_extension u hu
  refine ⟨L.toIsometryEquiv.trans (IsometryEquiv.vaddConst (embed (f 0))), ?_⟩
  intro z
  change L (embed z) + embed (f 0) = embed (f z)
  rw [hL]
  exact sub_add_cancel _ _

end Virial.Hex
