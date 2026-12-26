import Virial.BranchMessage
import Virial.PeriodQuotient
import Virial.DensityLimit
import Virial.Transform

/-!
# Thermodynamic limit along growing period quotients

The multiplier sequence is arbitrary and can be nonmonotone. The statements
quantify over every realization of the finite quotient graphs, including
different choices of representatives.
-/

noncomputable section
namespace Virial.Spectral

open MeasureTheory Filter
open scoped Topology

variable {X T E : Type} [AddCommGroup T] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph X} [G.LocallyFinite] {p : X → E} {L : T →+ E}
  {apart : X → X → Prop} {sites n : ℕ} {gap outer : ℝ}

def Limits (G : SimpleGraph X) (p : X → E) (L : T →+ E) (μ : Measure ℝ) (B : ℝ) : Prop :=
  ∀ (k : ℕ → ℕ), (∀ i, 6 ≤ k i) → Tendsto k atTop atTop →
    ∀ (Q : ∀ i, Volume G p L (k i)) (t : ℝ), 0 ≤ t →
    Tendsto (fun i => Dimer.density (Q i).graph Finset.univ t) atTop (𝓝 (rho μ B t)) ∧
    Tendsto (fun i => Dimer.logPressure (Q i).graph Finset.univ t) atTop (𝓝 (pressure μ B t))

theorem volume_limits [DecidableEq X]
    (h : Realization G p apart L (n + 1) sites gap outer)
    (r : X) {A : TreeSpace X →L[ℂ] TreeSpace X}
    (hs : IsSelfAdjoint A)
    (ha : ∀ f l, A f l = parentTerm (children G r) f l + ∑ x ∈ children G r l, f (x :: l))
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {B : ℝ} (he : Represents A μ B) :
    Limits G p L μ B := by
  intro k hk hg Q t ht
  have hne (i : ℕ) : (Finset.univ : Finset (Q i).W).Nonempty :=
    ⟨(Q i).π r, Finset.mem_univ _⟩
  have hd (l : List X) : (children G r l).card ≤ n + 1 := by
    cases l with
    | nil =>
      rw [children_root, SimpleGraph.card_neighborFinset_eq_degree, h.regular.degree_eq]
    | cons x l => exact (children_le h.regular r x l).trans (Nat.le_succ _)
  have hlim (u : ℝ) (hu : 0 < u) :
      Tendsto (fun i => Dimer.density (Q i).graph Finset.univ u) atTop (𝓝 (rho μ B u)) := by
    refine density_limit hd hs ha hu (he.positive hu) (W := fun i => (Q i).W)
      (fun i => (Q i).graph) hne ?_
    intro m
    filter_upwards [hg.eventually (eventually_ge_atTop (m * 2 + 6))] with i hi
    intro x
    obtain ⟨φ, hr, hedge, hinj⟩ := h.volume_map (m := m) hi (Q i) r x
    obtain ⟨R, hR, heq⟩ := quotient_message (fun a b => (h.contact a b).mp) r φ hedge hinj hu
    exact ⟨R, hR, by rw [heq, hr]⟩
  have hdeg (i : ℕ) := h.volume_degree (hk i) (Q i) r
  refine ⟨?_, Dimer.pressure_limit (W := fun i => (Q i).W)
    (fun i => (Q i).graph) hne (n+1) hdeg (rho μ B) (pressure μ B) hlim
    (pressure_cont μ B) (pressure_zero μ B) (fun _ => pressure_deriv μ B) t ht⟩
  rcases ht.eq_or_lt with h0 | hpos
  · subst t
    have heq (i : ℕ) : Dimer.density (Q i).graph Finset.univ 0 = 0 := by
      obtain ⟨hl, hu⟩ := Dimer.density_bounds (Q i).graph _ (hne i) _ (hdeg i)
        (le_refl (0 : ℝ))
      exact le_antisymm (by simpa using hu) hl
    simp only [heq, show rho μ B 0 = 0 by simp [rho]]
    exact tendsto_const_nhds
  · exact hlim t hpos

end Virial.Spectral
