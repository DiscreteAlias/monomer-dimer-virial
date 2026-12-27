import Virial.ResolventColumn
import Virial.CavityBound
import Virial.MatchingLimit
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# From a uniform root estimate to thermodynamic density

The vertex types are allowed to change at every stage of the limit.
-/

noncomputable section
namespace Virial.Spectral
open Filter
open scoped Topology

private lemma average {W : Type*} [DecidableEq W] (H : SimpleGraph W)
    (s : Finset W) (hs : s.Nonempty) (t d ε : ℝ)
    (h : ∀ x ∈ s, |1 - d - Dimer.vacancy H s x t| ≤ ε) :
    dist (Dimer.density H s t) d ≤ ε := by
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have eq : Dimer.density H s t - d =
      (∑ x ∈ s, (1 - d - Dimer.vacancy H s x t)) / (s.card : ℝ) := by
    rw [Dimer.density, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp
    ring
  rw [Real.dist_eq, eq, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans ?_)
  simp [mul_comm]

theorem density_limit {X : Type*} [DecidableEq X] {C : List X → Finset X}
    {D : ℕ} (hd : ∀ l, (C l).card ≤ D)
    {A : TreeSpace X →L[ℂ] TreeSpace X} (hs : IsSelfAdjoint A)
    (ha : ∀ f l, A f l = parentTerm C f l + ∑ x ∈ C l, f (x :: l))
    {t d : ℝ} (ht : 0 < t) (he : 1 - point t * green A (root X) (point t) = (d : ℂ))
    {W : ℕ → Type*} [∀ m, DecidableEq (W m)] [∀ m, Fintype (W m)]
    (H : ∀ m, SimpleGraph (W m))
    (hne : ∀ m, (Finset.univ : Finset (W m)).Nonempty)
    (hm : ∀ n, ∀ᶠ m in atTop, ∀ x : W m, ∃ R, Message C t R n ∧
      R [] = Dimer.vacancy (H m) Finset.univ x t) :
    Tendsto (fun m => Dimer.density (H m) Finset.univ t) atTop (𝓝 d) := by
  obtain ⟨a, f, hw, hf⟩ := column_exists hs ha ht
  have hz : Tendsto (fun m : ℕ => rate t D ^ m * energy t D f) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (rate_bounds ht D).1
      (rate_bounds ht D).2).mul_const (energy t D f)
  have hf' : f [] = ((1 - d : ℝ) : ℂ) := by
    rw [hf, Complex.ofReal_sub, Complex.ofReal_one, ← he, sub_sub_cancel]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n, hlt⟩ := (hz.eventually (gt_mem_nhds (show 0 < (ε / 2) ^ 2 by positivity))).exists
  filter_upwards [hm n] with m hm'
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply average _ _ (hne m)
  intro x _
  obtain ⟨R, hR, hr⟩ := hm' x
  have hb := (hw.root_bound ht hd hR).trans (le_of_lt hlt)
  rw [hf', ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hr] at hb
  exact le_of_sq_le_sq hb (by positivity)

end Virial.Spectral
