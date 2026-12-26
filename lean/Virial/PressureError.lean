import Virial.MatchingTaylor
import Virial.VolumeLimit
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Remainder estimates for finite period quotients

Compare one fixed quotient with an increasing sequence of larger quotients.
Passing to the thermodynamic limit preserves the uniform density estimate.
Cauchy's mean value theorem, applied with the comparison function
`u ↦ u^(n+1)`, gives the corresponding pressure estimate.
-/

noncomputable section
namespace Virial.Realization

open Filter MeasureTheory Spectral
open scoped Topology

variable {X T E : Type} [AddCommGroup T] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {G : SimpleGraph X} [G.LocallyFinite] {p : X → E} {L : T →+ E}
  {apart : X → X → Prop} {degree sites : ℕ} {gap outer : ℝ} {μ : Measure ℝ} {B : ℝ}

/-- Density comparison between a single quotient and the limiting law. -/
theorem volume_density_error (h : Realization G p apart L degree sites gap outer)
    (lim : Limits G p L μ B) (r : X) {n k : ℕ} (hk : n * 2 + 6 ≤ k)
    (Q : Volume G p L k) {t : ℝ} (ht : 0 ≤ t) :
    |Dimer.density Q.graph Finset.univ t - rho μ B t| ≤ (t * (degree : ℝ)) ^ (n + 1) := by
  have hk₀ : 6 ≤ k := by omega
  rcases ht.eq_or_lt with ht | ht
  · subst t
    have hne : (Finset.univ : Finset Q.W).Nonempty := ⟨Q.π r, Finset.mem_univ _⟩
    obtain ⟨hl, hu⟩ := Dimer.density_bounds Q.graph _ hne degree
      (h.volume_degree hk₀ Q r) (le_refl (0 : ℝ))
    have he : Dimer.density Q.graph Finset.univ 0 = 0 := le_antisymm (by simpa using hu) hl
    simp [he, rho]
  let j (i : ℕ) := k + i
  have hj (i : ℕ) : n * 2 + 6 ≤ j i := hk.trans (Nat.le_add_right _ _)
  have h₆ (i : ℕ) : 6 ≤ j i := hk₀.trans (Nat.le_add_right _ _)
  have hj' : Tendsto j atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with i hi
    exact hi.trans (Nat.le_add_left _ _)
  let Q' (i : ℕ) : Volume G p L (j i) := Classical.choice (h.volume (h₆ i))
  have hl := (lim j h₆ hj' Q' t ht.le).1
  have hconst : Tendsto (fun _ : ℕ => Dimer.density Q.graph Finset.univ t)
      atTop (𝓝 (Dimer.density Q.graph Finset.univ t)) := tendsto_const_nhds
  exact le_of_tendsto (hconst.sub hl).abs
    (Eventually.of_forall fun i => h.volume_density_bound r hk (hj i) Q (Q' i) ht)

private lemma compare_primitive {f d : ℝ → ℝ} {n : ℕ} {D t : ℝ} (ht : 0 < t)
    (hz : f 0 = 0) (hc : ContinuousOn f (Set.Icc 0 t))
    (hd : ∀ u, 0 < u → HasDerivAt f (d u / (2 * u)) u)
    (hb : ∀ u, 0 < u → |d u| ≤ (u * D) ^ (n + 1)) :
    |f t| ≤ (t * D) ^ (n + 1) / (2 * ((n : ℝ) + 1)) := by
  have hg (u : ℝ) : HasDerivAt (fun x : ℝ => x ^ (n + 1)) (((n : ℝ) + 1) * u ^ n) u := by
    simpa using hasDerivAt_pow (n + 1) u
  obtain ⟨c, hc', he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f
    (fun u => d u / (2 * u)) ht hc (fun u hu => hd u hu.1)
    (fun u => u ^ (n + 1)) (fun u => ((n : ℝ) + 1) * u ^ n)
    (continuous_id.pow _).continuousOn (fun u _ => hg u)
  rw [zero_pow (Nat.succ_ne_zero n), hz, sub_zero, sub_zero] at he
  have hc₀ : 0 < c := hc'.1
  have h₂ : 0 < 2 * c := by positivity
  have hn : 0 < ((n : ℝ) + 1) * c ^ n := by positivity
  have hft : f t = t ^ (n + 1) * (d c / (2 * c)) / (((n : ℝ) + 1) * c ^ n) :=
    (eq_div_iff hn.ne').mpr he.symm
  rw [hft, abs_div, abs_of_pos hn, abs_mul, abs_of_pos (pow_pos ht _), abs_div, abs_of_pos h₂]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (hb c hc₀) h₂.le) (pow_pos ht _).le) hn.le).trans_eq ?_
  rw [mul_pow c, mul_pow t, pow_succ c]
  field_simp

variable [IsProbabilityMeasure μ]

/-- The derivative identity gains a factor `1 / (2 (n + 1))` in the pressure
error relative to the density error bound. -/
theorem volume_pressure_error_sharp (h : Realization G p apart L degree sites gap outer)
    (lim : Limits G p L μ B) (r : X) {n k : ℕ} (hk : n * 2 + 6 ≤ k)
    (Q : Volume G p L k) {t : ℝ} (ht : 0 ≤ t) :
    |Dimer.logPressure Q.graph Finset.univ t - pressure μ B t| ≤
      (t * (degree : ℝ)) ^ (n + 1) / (2 * ((n : ℝ) + 1)) := by
  rcases ht.eq_or_lt with ht | ht
  · subst t
    simp [Dimer.logPressure_zero, pressure_zero]
  have hne : (Finset.univ : Finset Q.W).Nonempty := ⟨Q.π r, Finset.mem_univ _⟩
  refine compare_primitive
    (f := fun u => Dimer.logPressure Q.graph Finset.univ u - pressure μ B u)
    (d := fun u => Dimer.density Q.graph Finset.univ u - rho μ B u) ht ?_ ?_ ?_ ?_
  · simp [Dimer.logPressure_zero, pressure_zero]
  · intro u hu
    refine (Dimer.logPressure_continuousAt Q.graph Finset.univ hu.1).continuousWithinAt.sub ?_
    rcases hu.1.eq_or_lt with he | hp
    · subst u
      exact (pressure_cont μ B).mono (fun _ hy => hy.1)
    · exact (pressure_deriv μ B hp).continuousAt.continuousWithinAt
  · intro u hu
    rw [sub_div]
    exact (Dimer.logPressure_deriv Q.graph _ hne hu).sub (pressure_deriv μ B hu)
  · exact fun _ hu => h.volume_density_error lim r hk Q hu.le

/-- A bound with a constant independent of the depth. -/
theorem volume_pressure_error (h : Realization G p apart L degree sites gap outer)
    (lim : Limits G p L μ B) (r : X) {n k : ℕ} (hk : n * 2 + 6 ≤ k)
    (Q : Volume G p L k) {t : ℝ} (ht : 0 ≤ t) :
    |Dimer.logPressure Q.graph Finset.univ t - pressure μ B t| ≤
      (t * (degree : ℝ)) ^ (n + 1) / 2 := by
  refine (h.volume_pressure_error_sharp lim r hk Q ht).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) zero_lt_two
    (by linarith only [Nat.cast_nonneg (α := ℝ) n])

end Virial.Realization
