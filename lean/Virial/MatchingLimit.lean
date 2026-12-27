import Virial.Matching
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-!
# Pressure convergence from convergence of the occupied fraction

The vacancy recurrence bounds the probability of occupation by the activity
times the degree. Thus the derivative of the pressure per vertex is bounded
uniformly all the way down to zero. Integrate this derivative from zero and
pass to the limit by dominated convergence.
-/

noncomputable section
namespace Virial.Dimer

open Filter MeasureTheory
open scoped Topology

section FiniteVolume
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- Fraction of vertices covered by dimers, averaged over the matching law. -/
def density (s : Finset V) (t : ℝ) : ℝ :=
  1 - (∑ x ∈ s, vacancy G s x t) / (s.card : ℝ)

/-- Pressure per vertex. -/
def logPressure (s : Finset V) (t : ℝ) : ℝ :=
  Real.log (Z G s t) / (s.card : ℝ)

theorem logPressure_zero (s : Finset V) : logPressure G s 0 = 0 := by
  simp [logPressure, Z_zero]

theorem logPressure_continuousAt (s : Finset V) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousAt (logPressure G s) t :=
  ((Z_continuous G s).continuousAt.log (Z_pos G s ht).ne').div_const _

theorem logPressure_deriv (s : Finset V) (hs : s.Nonempty) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (logPressure G s) (density G s t / (2 * t)) t :=
  pressure_deriv G s hs ht

variable [G.LocallyFinite]

/-- Occupation of a fixed site costs one dimer incident to it. -/
theorem occupation_le (s : Finset V) (x : V) (hx : x ∈ s) {t : ℝ} (ht : 0 ≤ t)
    (D : ℕ) (hd : (G.neighborFinset x).card ≤ D) :
    1 - vacancy G s x t ≤ t * (D : ℝ) := by
  let N := (G.neighborFinset x).filter (fun y => y ∈ s)
  let A := ∑ y ∈ N, vacancy G (s.erase x) y t
  have hb (y : V) (hy : y ∈ N) :
      0 < vacancy G (s.erase x) y t ∧ vacancy G (s.erase x) y t ≤ 1 := by
    obtain ⟨hxy, hys⟩ := Finset.mem_filter.mp hy
    exact vacancy_bounds G _ _ (Finset.mem_erase.mpr
      ⟨((G.mem_neighborFinset x y).mp hxy).ne', hys⟩) ht
  have hA : 0 ≤ A := Finset.sum_nonneg fun y hy => (hb y hy).1.le
  have hAD : A ≤ (D : ℝ) := by
    calc
      A ≤ ∑ _y ∈ N, (1 : ℝ) := Finset.sum_le_sum fun y hy => (hb y hy).2
      _ = (N.card : ℝ) := by simp
      _ ≤ (D : ℝ) := Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans hd)
  have hp : 0 < 1 + t * A := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht hA)
  have he : vacancy G s x t * (1 + t * A) = 1 := by
    rw [vacancy_rec G s x hx ht]
    exact inv_mul_cancel₀ hp.ne'
  calc
    1 - vacancy G s x t = vacancy G s x t * (t * A) := by linarith only [he]
    _ ≤ t * A := mul_le_of_le_one_left (mul_nonneg ht hA) (vacancy_bounds G s x hx ht).2
    _ ≤ t * (D : ℝ) := mul_le_mul_of_nonneg_left hAD ht

theorem density_bounds (s : Finset V) (hs : s.Nonempty) (D : ℕ)
    (hd : ∀ x, (G.neighborFinset x).card ≤ D) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ density G s t ∧ density G s t ≤ t * (D : ℝ) := by
  have hn : 0 < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have he : density G s t =
      (∑ x ∈ s, (1 - vacancy G s x t)) / (s.card : ℝ) := by
    rw [density, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      sub_div, div_self hn.ne']
  rw [he]
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun x hx =>
      sub_nonneg.mpr (vacancy_bounds G s x hx ht).2) hn.le
  · rw [div_le_iff₀ hn]
    calc
      _ ≤ ∑ _x ∈ s, t * (D : ℝ) :=
        Finset.sum_le_sum fun x hx => occupation_le G s x hx ht D (hd x)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- A uniform bound on the integrand in thermodynamic integration. -/
theorem norm_logPressure_deriv_le (s : Finset V) (hs : s.Nonempty) (D : ℕ)
    (hd : ∀ x, (G.neighborFinset x).card ≤ D) {t : ℝ} (ht : 0 < t) :
    ‖deriv (logPressure G s) t‖ ≤ (D : ℝ) / 2 := by
  have hp : 0 < 2 * t := mul_pos zero_lt_two ht
  obtain ⟨h₀, h₁⟩ := density_bounds G s hs D hd ht.le
  rw [(logPressure_deriv G s hs ht).deriv, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg h₀ hp.le), div_le_iff₀ hp]
  exact h₁.trans_eq (by ring)

end FiniteVolume

/-- Recover a function from its integrable derivative on the open positive axis.
At zero, only the right limit and the normalization are needed. -/
private theorem integrate_from_zero {f : ℝ → ℝ} (hc : ContinuousWithinAt f (Set.Ici 0) 0)
    (hz : f 0 = 0) (hd : ∀ u, 0 < u → DifferentiableAt ℝ f u)
    {t : ℝ} (ht : 0 ≤ t) (hi : IntegrableOn (deriv f) (Set.Ioc 0 t)) :
    (∫ u in Set.Ioc 0 t, deriv f u) = f t := by
  have hcont : ContinuousOn f (Set.Icc 0 t) := by
    intro u hu
    rcases hu.1.eq_or_lt with hu₀ | hu₀
    · subst u
      exact hc.mono (fun _ hy => hy.1)
    · exact (hd u hu₀).continuousAt.continuousWithinAt
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hi
  rw [← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont
      (fun u hu => (hd u hu.1).hasDerivAt) hint, hz, sub_zero]

/-- Pointwise convergence of dimer densities on uniformly bounded degree
graphs gives pointwise pressure convergence to the normalized primitive.
The vertex types and cardinalities may vary with the volume. -/
theorem pressure_limit {W : ℕ → Type*} [∀ m, DecidableEq (W m)] [∀ m, Fintype (W m)]
    (H : ∀ m, SimpleGraph (W m)) [∀ m, (H m).LocallyFinite]
    (hne : ∀ m, (Finset.univ : Finset (W m)).Nonempty) (D : ℕ)
    (hd : ∀ m x, ((H m).neighborFinset x).card ≤ D) (p P : ℝ → ℝ)
    (lim : ∀ t, 0 < t → Tendsto (fun m => density (H m) Finset.univ t) atTop (𝓝 (p t)))
    (hc : ContinuousWithinAt P (Set.Ici 0) 0) (hz : P 0 = 0)
    (hder : ∀ t, 0 < t → HasDerivAt P (p t / (2 * t)) t) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun m => logPressure (H m) Finset.univ t) atTop (𝓝 (P t)) := by
  let F : ℕ → ℝ → ℝ := fun m => logPressure (H m) Finset.univ
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 t)
  have hmem : ∀ᵐ u ∂μ, u ∈ Set.Ioc 0 t := ae_restrict_mem measurableSet_Ioc
  have hpos : ∀ᵐ u ∂μ, 0 < u := hmem.mono (fun _ hu => hu.1)
  have hbound (m : ℕ) (u : ℝ) (hu : 0 < u) : ‖deriv (F m) u‖ ≤ (D : ℝ) / 2 :=
    norm_logPressure_deriv_le (H m) Finset.univ (hne m) D (hd m) hu
  have hlim (u : ℝ) (hu : 0 < u) :
      Tendsto (fun m => deriv (F m) u) atTop (𝓝 (deriv P u)) := by
    have he (m : ℕ) : deriv (F m) u = density (H m) Finset.univ u / (2 * u) :=
      (logPressure_deriv (H m) Finset.univ (hne m) hu).deriv
    simp_rw [he, (hder u hu).deriv]
    exact (lim u hu).div_const _
  have hb : Integrable (fun _ : ℝ => (D : ℝ) / 2) μ := by
    change IntegrableOn (fun _ : ℝ => (D : ℝ) / 2) (Set.Ioc 0 t) volume
    exact continuous_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hm (m : ℕ) : AEStronglyMeasurable (deriv (F m)) μ :=
    aestronglyMeasurable_deriv _ _
  have hb' (m : ℕ) : ∀ᵐ u ∂μ, ‖deriv (F m) u‖ ≤ (D : ℝ) / 2 := hpos.mono (hbound m)
  have hFint (m : ℕ) : (∫ u, deriv (F m) u ∂μ) = F m t :=
    integrate_from_zero (logPressure_continuousAt (H m) Finset.univ le_rfl).continuousWithinAt
      (logPressure_zero (H m) Finset.univ)
      (fun _ hu => (logPressure_deriv (H m) Finset.univ (hne m) hu).differentiableAt)
      ht (hb.mono' (hm m) (hb' m))
  have hPint : (∫ u, deriv P u ∂μ) = P t := by
    refine integrate_from_zero hc hz (fun u hu => (hder u hu).differentiableAt) ht
      (hb.mono' (aestronglyMeasurable_deriv _ _) ?_)
    exact hpos.mono fun u hu =>
      le_of_tendsto (hlim u hu).norm (Eventually.of_forall fun m => hbound m u hu)
  have h := tendsto_integral_of_dominated_convergence (fun _ => (D : ℝ) / 2)
    hm hb hb' (hpos.mono hlim)
  simpa only [hFint, hPint] using h

end Virial.Dimer
