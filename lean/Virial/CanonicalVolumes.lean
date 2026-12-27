import Virial.CanonicalEntropy
import Virial.VolumeGrowth
import Virial.VolumeLimit

/-! Fixed-size entropy along every growing period quotient. The counting
definition is independent of the pressure, measure and coefficient sequences. -/
noncomputable section
namespace Virial.Spectral
open Filter MeasureTheory
open scoped Topology

variable {X T E : Type} [AddCommGroup T] [NormedAddCommGroup E]
  {G : SimpleGraph X} {p : X → E} {L : T →+ E} {d a b : ℝ}

/-- Every size sequence approaching covered fraction d has limiting
entropy a. The specified rounded sequence makes the assertion nonvacuous. -/
def CountsAt (G : SimpleGraph X) (p : X → E) (L : T →+ E) (d a : ℝ) : Prop :=
  ∀ (k : ℕ → ℕ), (∀ j, 6 ≤ k j) → Tendsto k atTop atTop →
    ∀ Q : ∀ j, Volume G p L (k j),
    let v := fun j => ((Finset.univ : Finset (Q j).W).card : ℝ)
    let r := fun j => ⌊d * v j / 2⌋₊
    Tendsto (fun j => 2 * (r j : ℝ) / v j) atTop (𝓝 d) ∧
    ∀ i : ℕ → ℕ, Tendsto (fun j => 2 * (i j : ℝ) / v j) atTop (𝓝 d) →
      Dimer.HasCanonicalEntropy (W := fun j => (Q j).W) (fun j => (Q j).graph)
        (fun _ => Finset.univ) i a

theorem CountsAt.unique (ha : CountsAt G p L d a) (hb : CountsAt G p L d b)
    (hQ : ∀ k : ℕ, 6 ≤ k → Nonempty (Volume G p L k)) : a = b := by
  let k := fun j : ℕ => j + 6
  have hk (j : ℕ) : 6 ≤ k j := by dsimp [k]; omega
  have hg : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop n] with j hj
    exact hj.trans (Nat.le_add_right _ _)
  let Q := fun j => Classical.choice (hQ (k j) (hk j))
  have h₁ := ha k hk hg Q
  have h₂ := hb k hk hg Q
  exact tendsto_nhds_unique (h₁.2 _ h₁.1).2 (h₂.2 _ h₂.1).2

/-- Equivalence on the full physical domain below saturation, plus the
convergent expansion of the limiting log counts at small positive density. -/
structure CanonicalLimits (G : SimpleGraph X) (p : X → E) (L : T →+ E)
    (μ : Measure ℝ) (B D : ℝ) (a : ℕ → ℝ) : Prop where
  limits : Limits G p L μ B
  equivalence : ∀ d : ℝ, 0 ≤ d → d < 1 → ∀ b : ℝ, CountsAt G p L d b ↔ b = entropy μ B d
  expansion : ∀ᶠ d in 𝓝[>] (0 : ℝ),
    CountsAt G p L d (entropyBase D d + ∑' l : ℕ, a l * d ^ l)

variable [InnerProductSpace ℝ E] [G.LocallyFinite]
  {apart : X → X → Prop} {degree sites : ℕ} {gap outer : ℝ}
  {μ : Measure ℝ} [IsProbabilityMeasure μ] {B D : ℝ} {c : ℕ → ℝ}

theorem Limits.canonical (hl : Limits G p L μ B)
    (h : Realization G p apart L degree sites gap outer)
    (hQ : ∀ k : ℕ, 6 ≤ k → Nonempty (Volume G p L k))
    (hm : 0 < ∫ y in Set.Icc 0 B, y ∂μ) (hr : FullRange μ B) (he : EntropyExpansion μ B D c) :
    CanonicalLimits G p L μ B D c := by
  have hs (u : ℝ) (hu : 0 ≤ u) (hu' : u < 1) : CountsAt G p L u (entropy μ B u) := by
    intro k hk hg Q
    have hv := h.volume_growth hg Q
    refine ⟨Dimer.rounded_density hv hu,fun i hi => ?_⟩
    exact hr.fixed_size hm (W := fun j => (Q j).W) (fun j => (Q j).graph)
      (fun _ => Finset.univ) hv (fun t ht => (hl k hk hg Q t ht.le).2) hu hu' i hi
  refine ⟨hl,?_,?_⟩
  · intro u hu hu' y
    exact ⟨fun hy => hy.unique (hs u hu hu') hQ,fun hy => hy.symm ▸ hs u hu hu'⟩
  · filter_upwards [he.physical,self_mem_nhdsWithin,
      (gt_mem_nhds (show (0 : ℝ) < 1 from one_pos) : ∀ᶠ u in 𝓝 (0 : ℝ), u < 1).filter_mono
        nhdsWithin_le_nhds] with u hc hu hu'
    rw [hc.tsum_eq,show entropyBase D u + (entropy μ B u - entropyBase D u) =
      entropy μ B u by ring]
    exact hs u (le_of_lt hu) hu'

end Virial.Spectral
