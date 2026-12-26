import Virial.Multiplicity
import Virial.Bounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Quadratic comparison on a circle

The two circular tests in `audit/lead/proof.md` compare the density minus its
target with `γ u²` in the real scalar product. This file derives a repeated
fiber directly from that comparison, using the maximum modulus principle
instead of a winding number calculation.
-/

open Set Metric MeasureTheory
open scoped ComplexConjugate ENNReal Topology

namespace Virial.Pressure

variable {c p γ : ℂ} {r : ℝ} {g T : ℂ → ℂ} {E : ℂ → ℝ}

/-- The real scalar product remains positive when the comparison value `t`
has the strict margin used by the checker and the error is at most `e`. -/
theorem dot_pos_of_error {x t v : ℂ} {e : ℝ}
    (herr : ‖x - t‖ ≤ e) (hmargin : 0 < ((t - p) * conj v).re - e * ‖v‖) :
    0 < ((x - p) * conj v).re := by
  have hle : ((t - x) * conj v).re ≤ e * ‖v‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, norm_sub_rev]
    exact mul_le_mul_of_nonneg_right herr (norm_nonneg _)
  have h := hle.trans_lt (sub_pos.mp hmargin)
  have heq : (x - p) * conj v = (t - p) * conj v - (t - x) * conj v := by ring
  rw [heq, Complex.sub_re]
  exact sub_pos.mpr h

/-- A positive real multiple of the comparison vector may be used after
multiplication by the density difference. -/
private lemma re_pos_of_product {q f v : ℂ} {t : ℝ}
    (hdot : 0 < (f * conj v).re) (ht : 0 < t) (heq : q * f = (t : ℂ) * v) :
    0 < q.re := by
  have hsym : (v * conj f).re = (f * conj v).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hpos : 0 < (q * f * conj f).re := by
    rw [heq, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hsym]
    exact mul_pos ht hdot
  rw [mul_assoc, Complex.mul_conj, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] at hpos
  exact pos_of_mul_pos_left hpos (Complex.normSq_nonneg _)

/-- If a holomorphic function vanishes at the center, its real part cannot be
strictly positive on the entire circle. Apply maximum modulus to `exp (-Q)`. -/
private lemma no_positive_boundary {Q : ℂ → ℂ} (hr : 0 < r)
    (hQ : DifferentiableOn ℂ Q (closedBall c r)) (hc : Q c = 0)
    (hpos : ∀ z ∈ sphere c r, 0 < (Q z).re) : False := by
  let F : ℂ → ℂ := fun z => Complex.exp (-(Q z))
  have hF : DifferentiableOn ℂ F (closedBall c r) := hQ.neg.cexp
  obtain ⟨z, hz, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    isBounded_ball ⟨c, mem_ball_self hr⟩ (hF.diffContOnCl_ball Subset.rfl)
  have h : ‖F c‖ ≤ ‖F z‖ := hmax (subset_closure (mem_ball_self hr))
  dsimp only [F] at h
  rw [Complex.norm_exp, Complex.norm_exp, Real.exp_le_exp, hc, neg_zero, Complex.zero_re,
    Complex.neg_re] at h
  exact (hpos z (frontier_ball_subset_sphere hz)).not_ge (neg_nonneg.mp h)

private lemma normalized_radius {z : ℂ} (hr : 0 < r) (hz : z ∈ sphere c r) :
    ‖(z - c) / (r : ℂ)‖ = 1 ∧ c + (r : ℂ) * ((z - c) / (r : ℂ)) = z := by
  constructor
  · rw [norm_div, ← dist_eq_norm, mem_sphere.mp hz, Complex.norm_of_nonneg hr.le,
      div_self hr.ne']
  · rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
    ring

private lemma dot_on_sphere (hr : 0 < r)
    (hdot : ∀ u : ℂ, ‖u‖ = 1 →
      0 < ((g (c + (r : ℂ) * u) - p) * conj (γ * u ^ 2)).re)
    {z : ℂ} (hz : z ∈ sphere c r) :
    0 < ((g z - p) * conj (γ * (z - c) ^ 2)).re := by
  let u := (z - c) / (r : ℂ)
  obtain ⟨hu, hzu⟩ := normalized_radius hr hz
  have hd := hdot u hu
  change c + (r : ℂ) * u = z at hzu
  rw [hzu] at hd
  have hscale : γ * (z - c) ^ 2 = γ * u ^ 2 * (↑(r ^ 2) : ℂ) := by
    have hdiff : z - c = (r : ℂ) * u :=
      (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')).symm
    rw [hdiff, Complex.ofReal_pow]
    ring
  rw [hscale, map_mul, Complex.conj_ofReal, ← mul_assoc, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_pos hd (sq_pos_of_pos hr)

/-- Positive comparison with the second harmonic forces two distinct
preimages or a preimage with zero derivative. No zero count is assumed.

With no preimage, divide `γ(z-c)²` by `g-p`. With one simple preimage `a`,
multiply the boundary numerator by `|z-a|²`. On the circle the conjugate
factor is `r²/(z-c) - conj (a-c)`. The remaining factor `z-a` cancels the
simple zero via `dslope`, leaving a holomorphic quotient zero at `c`. -/
theorem repeatedFiber_of_circle (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (closedBall c r))
    (hdot : ∀ u : ℂ, ‖u‖ = 1 →
      0 < ((g (c + (r : ℂ) * u) - p) * conj (γ * u ^ 2)).re) :
    RepeatedFiber g (ball c r) p := by
  by_contra hnone
  have hinner : ∀ z ∈ closedBall c r, g z = p → z ∈ ball c r := by
    intro z hz heq
    refine mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp hz) ?_)
    intro he
    have h := dot_on_sphere hr hdot (mem_sphere.mpr he)
    rw [heq, sub_self, zero_mul, Complex.zero_re] at h
    exact lt_irrefl _ h
  by_cases hpre : ∃ a ∈ ball c r, g a = p
  · obtain ⟨a, ha, hap⟩ := hpre
    have hda : deriv g a ≠ 0 := by
      intro hzero
      apply hnone
      refine Or.inr ⟨a, ha, hap, ?_⟩
      rw [← hzero]
      exact (hg.differentiableAt (closedBall_mem_nhds_of_mem ha)).hasDerivAt
    have hd : DifferentiableOn ℂ (dslope g a) (closedBall c r) :=
      (Complex.differentiableOn_dslope (closedBall_mem_nhds_of_mem ha)).mpr hg
    have hmul (z : ℂ) : (z - a) * dslope g a z = g z - p := by
      rw [← smul_eq_mul, sub_smul_dslope, hap]
    have hdn : ∀ z ∈ closedBall c r, dslope g a z ≠ 0 := by
      intro z hz hzero
      have hzp : g z = p := sub_eq_zero.mp (by rw [← hmul z, hzero, mul_zero])
      have hza : z = a := by
        by_contra hne
        exact hnone (Or.inl ⟨z, hinner z hz hzp, a, ha, hne, hzp, hap⟩)
      rw [hza, dslope_same] at hzero
      exact hda hzero
    let N : ℂ → ℂ := fun z => γ * (z - c) * ((r : ℂ) ^ 2 - conj (a - c) * (z - c))
    have hN : DifferentiableOn ℂ N (closedBall c r) := by
      unfold N
      fun_prop
    let Q : ℂ → ℂ := fun z => N z / dslope g a z
    have hQ : DifferentiableOn ℂ Q (closedBall c r) := hN.fun_div hd hdn
    refine no_positive_boundary hr hQ (by simp [Q, N]) ?_
    intro z hz
    have hza : z ≠ a := sphere_disjoint_ball.ne_of_mem hz ha
    refine re_pos_of_product (dot_on_sphere hr hdot hz)
      (Complex.normSq_pos.mpr (sub_ne_zero.mpr hza)) ?_
    have hr2 : (r : ℂ) ^ 2 = (z - c) * conj (z - c) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← dist_eq_norm, mem_sphere.mp hz,
        Complex.ofReal_pow]
    have hconj : conj (z - a) = conj (z - c) - conj (a - c) := by
      rw [← map_sub]
      congr 1
      ring
    dsimp only [Q]
    rw [← hmul z, mul_comm (z - a), ← mul_assoc,
      div_mul_cancel₀ _ (hdn z (sphere_subset_closedBall hz)), ← Complex.mul_conj, hconj]
    dsimp only [N]
    rw [hr2]
    ring
  · have hdn : ∀ z ∈ closedBall c r, g z - p ≠ 0 := by
      intro z hz hzero
      have hzp := sub_eq_zero.mp hzero
      exact hpre ⟨z, hinner z hz hzp, hzp⟩
    let N : ℂ → ℂ := fun z => γ * (z - c) ^ 2
    have hN : DifferentiableOn ℂ N (closedBall c r) := by
      unfold N
      fun_prop
    let Q : ℂ → ℂ := fun z => N z / (g z - p)
    have hQ : DifferentiableOn ℂ Q (closedBall c r) :=
      hN.fun_div (hg.sub_const p) hdn
    refine no_positive_boundary hr hQ (by simp [Q, N]) ?_
    intro z hz
    refine re_pos_of_product (dot_on_sphere hr hdot hz) (zero_lt_one : (0 : ℝ) < 1) ?_
    dsimp only [Q, N]
    rw [div_mul_cancel₀ _ (hdn z (sphere_subset_closedBall hz)), Complex.ofReal_one, one_mul]

/-- The exact two comparison tests in `audit/lead/proof.md`. The reference
density `T u` and the error bound `E u` are indexed by the radial unit
vector. The checker estimates both on each of its small arcs. -/
theorem circle_enclosures {ρ : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (closedBall c r))
    (herr : ∀ u : ℂ, ‖u‖ = 1 → ‖g (c + (r : ℂ) * u) - T u‖ ≤ E u)
    (hmargin : ∀ u : ℂ, ‖u‖ = 1 →
      0 < ((T u - p) * conj (γ * u ^ 2)).re - E u * ‖γ * u ^ 2‖)
    (hpeak : ∀ u : ℂ, ‖u‖ = 1 → ‖T u‖ + E u < ρ) :
    RepeatedFiber g (ball c r) p ∧ ∀ z ∈ sphere c r, ‖g z‖ < ρ := by
  constructor
  · exact repeatedFiber_of_circle (γ := γ) hr hg fun u hu =>
      dot_pos_of_error (herr u hu) (hmargin u hu)
  · intro z hz
    let u := (z - c) / (r : ℂ)
    obtain ⟨hu, hzu⟩ := normalized_radius hr hz
    have he := herr u hu
    change c + (r : ℂ) * u = z at hzu
    rw [hzu] at he
    calc
      ‖g z‖ = ‖T u + (g z - T u)‖ := by congr 1; ring
      _ ≤ ‖T u‖ + ‖g z - T u‖ := norm_add_le _ _
      _ ≤ ‖T u‖ + E u := add_le_add le_rfl he
      _ < ρ := hpeak u hu

/-- Radius bound for either circular test. The hypotheses use only strict
bounds on the boundary and access set, the geometric cutoffs, the spectral
identities and agreement with the pressure germ at a finite access point.
The multiplicity conclusion is proved internally. -/
theorem radius_lt_of_circle (P : FormalMultilinearSeries ℂ ℂ ℂ)
    {ρ L : ℝ} {A : Set ℂ} {V : ℂ → ℂ} {w : ℂ}
    (hr : 0 < r) (hx : 0 ≤ c.re - r) (hy : r < c.im)
    (hL : L < 3 * (c.re - r) ^ 2 - (c.im + r) ^ 2)
    (hA : IsPreconnected A) (hjoin : (closedBall c r ∩ A).Nonempty) (hw : w ∈ A)
    (hg : AnalyticOnNhd ℂ g (closedBall c r ∪ A))
    (hV : AnalyticOnNhd ℂ V (closedBall c r ∪ A))
    (herr : ∀ u : ℂ, ‖u‖ = 1 → ‖g (c + (r : ℂ) * u) - T u‖ ≤ E u)
    (hmargin : ∀ u : ℂ, ‖u‖ = 1 →
      0 < ((T u - p) * conj (γ * u ^ 2)).re - E u * ‖γ * u ^ 2‖)
    (hpeak : ∀ u : ℂ, ‖u‖ = 1 → ‖T u‖ + E u < ρ)
    (haccess : ∀ z ∈ A, ‖g z‖ < ρ) (hstart : P.sum ∘ g =ᶠ[𝓝 w] V)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hmoment : 0 < ∫ y in Icc 0 L, y ∂μ)
    (hspec : ∀ z ∈ ball c r, g z = ∫ y in Icc 0 L, kernel z y ∂μ)
    (hder : ∀ z ∈ ball c r, HasDerivAt V (-(g z / z)) z) :
    P.radius < ENNReal.ofReal ρ := by
  obtain ⟨hfiber, hbd⟩ := circle_enclosures hr
    (hg.differentiableOn.mono subset_union_left) herr hmargin hpeak
  have hin {z : ℂ} (hz : ‖g z‖ < ρ) : g z ∈ eball (0 : ℂ) (ENNReal.ofReal ρ) := by
    rw [mem_eball, edist_dist, dist_zero_right]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).mpr hz
  have hfront : MapsTo g (frontier (ball c r)) (eball 0 (ENNReal.ofReal ρ)) :=
    fun z hz => hin (hbd z (frontier_ball_subset_sphere hz))
  have hsub : closure (ball c r) ⊆ closedBall c r ∪ A :=
    closure_ball_subset_closedBall.trans subset_union_left
  have hclosed := mapsTo_eball_closure_of_frontier isBounded_ball (hg.mono hsub) hfront
  rw [closure_ball c hr.ne'] at hclosed
  have hU := IsPreconnected.union' hjoin (convex_closedBall c r).isPreconnected hA
  have hmap : MapsTo g A (eball 0 (ENNReal.ofReal ρ)) := fun z hz => hin (haccess z hz)
  refine radius_lt_of_repeatedFiber P isOpen_ball (convex_ball c r)
    (ball_subset_closedBall.trans subset_union_left) hU (Or.inr hw) hg hV
    (hclosed.union hmap) hstart ?_ hfiber
  intro z hz
  have hdist : ‖z - c‖ < r := mem_ball_iff_norm.mp hz
  have hre := (Complex.abs_re_le_norm (z - c)).trans_lt hdist
  have him := (Complex.abs_im_le_norm (z - c)).trans_lt hdist
  rw [Complex.sub_re, abs_lt] at hre
  rw [Complex.sub_im, abs_lt] at him
  have hpos : 0 < z.im := by linarith only [him.1, hy]
  refine deriv_im_neg_of_spectral μ hmoment hpos ?_ (hspec z hz) (hder z hz)
  exact Virial.Bounds.sector hx (by linarith only [hre.1]) hpos.le
    (by linarith only [him.2]) hL

end Virial.Pressure
