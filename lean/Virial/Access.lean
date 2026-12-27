import Virial.VirialExpansion

/-!
# From a finite access segment to the germ at infinity

Both factors of y - λ² have modulus at least Im λ, so the first moment
alone controls the tail. The high half-plane is connected and meets the
finite access set. The upper endpoint may be included.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Virial.Spectral
open Virial.Pressure

variable {X : Type*} [DecidableEq X] {G : SimpleGraph X} [G.LocallyFinite]
  {n : ℕ} {r : X} {A : TreeSpace X →L[ℂ] TreeSpace X} {μ : Measure ℝ}
  {m : ℕ → ℝ} {ρ H : ℝ} {D : Set ℂ}

theorem kernel_height {z : ℂ} (hz : 0 < z.im) {y : ℝ} (hy : 0 ≤ y) :
    ‖kernel z y‖ ≤ y / z.im ^ 2 := by
  have hm : z.im ≤ ‖(Real.sqrt y : ℂ) - z‖ := by
    simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hz] using
      Complex.abs_im_le_norm ((Real.sqrt y : ℂ) - z)
  have hp : z.im ≤ ‖(Real.sqrt y : ℂ) + z‖ := by
    simpa only [Complex.add_im, Complex.ofReal_im, zero_add, abs_of_pos hz] using
      Complex.abs_im_le_norm ((Real.sqrt y : ℂ) + z)
  have hd : z.im ^ 2 ≤ ‖(y : ℂ) - z ^ 2‖ := by
    have he : (Real.sqrt y : ℂ) ^ 2 = y := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hy]
    rw [← he, sq_sub_sq, norm_mul, sq]
    exact mul_le_mul hp hm hz.le (norm_nonneg _)
  rw [kernel, norm_div, Complex.norm_of_nonneg hy]
  exact div_le_div_of_nonneg_left hy (by positivity) hd

theorem RootLaw.height_bound (law : RootLaw G r n A μ) {z : ℂ} (hz : 0 < z.im) :
    ‖g A z‖ ≤ ((n : ℝ) + 1) / z.im ^ 2 := by
  letI := law.probability
  have hi : IntegrableOn (fun y : ℝ => y / z.im ^ 2) (Icc 0 (4 * (n : ℝ))) μ :=
    (continuous_id.div_const _).integrableOn_Icc
  have hmem : ∀ᵐ y ∂μ.restrict (Icc 0 (4 * (n : ℝ))), y ∈ Icc 0 (4 * (n : ℝ)) :=
    ae_restrict_mem measurableSet_Icc
  rw [law.transform z hz, ← law.moment, ← integral_div]
  exact norm_integral_le_of_norm_le hi (hmem.mono fun _ hy => kernel_height hz hy.1)

theorem height_cutoffs :
    ((3 : ℝ) + 1) / 8 ^ 2 < 9932/10000 ∧
    ((3 : ℝ) + 1) / 8 ^ 2 < 97/100 ∧
    ((4 : ℝ) + 1) / 8 ^ 2 < 94/100 := by norm_num

theorem VirialExpansion.extend_access (ex : VirialExpansion A μ (4 * n) m)
    (law : RootLaw G r n A μ) (hD : IsPreconnected D)
    (hupper : D ⊆ {z : ℂ | 0 < z.im}) (haccess : ∀ z ∈ D, ‖g A z‖ < ρ)
    (hH : 0 < H) (hhigh : ((n : ℝ) + 1) / H ^ 2 < ρ) (htop : ∃ z ∈ D, H ≤ z.im) :
    ∃ (U : Set ℂ) (w : ℂ), D ⊆ U ∧ IsPreconnected U ∧ w ∈ U ∧
      U ⊆ {z : ℂ | 0 < z.im} ∧ (∀ z ∈ U, ‖g A z‖ < ρ) ∧
      (pressureSeries m).sum ∘ g A =ᶠ[𝓝 w] V μ (4 * n) := by
  let S := {z : ℂ | H ≤ z.im}
  have hS : Convex ℝ S := convex_halfSpace_ge Complex.imLm.isLinear H
  have hmeet : (D ∩ S).Nonempty := by
    obtain ⟨z, hz, h⟩ := htop
    exact ⟨z, hz, h⟩
  obtain ⟨R, _, hR⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp ex.start
  let w : ℂ := (max H R : ℝ) * Complex.I
  have hw : w.im = max H R := by simp [w]
  have hsw : w ∈ S := show H ≤ w.im from hw.symm ▸ le_max_left _ _
  have hn : R ≤ ‖w‖ :=
    (show R ≤ w.im from hw.symm ▸ le_max_right _ _).trans
      ((le_abs_self _).trans (Complex.abs_im_le_norm w))
  refine ⟨D ∪ S, w, subset_union_left, IsPreconnected.union' hmeet hD hS.isPreconnected,
    Or.inr hsw, Set.union_subset hupper (fun _ hz => hH.trans_le hz), ?_,
    hR (show w ∈ {z : ℂ | R ≤ ‖z‖} from hn) (hH.trans_le hsw)⟩
  rintro z (hz | hz)
  · exact haccess z hz
  · have hhz : H ≤ z.im := hz
    exact (law.height_bound (hH.trans_le hhz)).trans_lt
      ((div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hH.le hhz 2)).trans_lt hhigh)

end Virial.Spectral
