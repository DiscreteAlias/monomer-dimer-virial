import Virial.PathOperator
import Virial.SpectralMeasure
import Virial.Branches
import Virial.Transform

/-!
# The rooted path-tree law of a regular graph

The Hilbert space includes words that are not simple paths. Such words
are isolated and do not contribute to any moment at the empty word.
-/

noncomputable section
namespace Virial.Spectral
open Set MeasureTheory

variable {X : Type*} [DecidableEq X] {G : SimpleGraph X} [G.LocallyFinite]
  {n : ℕ} {r : X} {A : TreeSpace X →L[ℂ] TreeSpace X} {μ : Measure ℝ}

/-- The spectral data, including the actual adjacency formula on every word. -/
structure RootLaw (G : SimpleGraph X) [G.LocallyFinite] (r : X) (n : ℕ)
    (A : TreeSpace X →L[ℂ] TreeSpace X) (μ : Measure ℝ) : Prop where
  adjacency : ∀ f l, A f l = parentTerm (children G r) f l +
    ∑ x ∈ children G r l, f (x :: l)
  selfAdjoint : IsSelfAdjoint A
  norm_le : ‖A‖ ≤ 2 * Real.sqrt n
  odd : ∀ z : ℂ, z.im ≠ 0 → green A (root X) (-z) = -green A (root X) z
  probability : IsProbabilityMeasure μ
  support : μ (Icc 0 (4 * (n : ℝ)))ᶜ = 0
  moment : (∫ y in Icc 0 (4 * (n : ℝ)), y ∂μ) = n + 1
  moments : ∀ k : ℕ, (∫ y : ℝ, y ^ k ∂μ) = ‖(A ^ k) (root X)‖ ^ 2
  transform : Represents A μ (4 * n)

theorem root_law (hn : 1 ≤ n) (h : G.IsRegularOfDegree (n + 1)) (r : X) :
    ∃ A μ, RootLaw G r n A μ := by
  have hr : (children G r []).card = n + 1 := by rw [children_root]; exact h r
  obtain ⟨A, hs, hb, he, ha, ho⟩ := path_operator hn (children G r) hr (children_le h r)
  have hu : ‖root X‖ = 1 := by
    rw [root, lp.norm_single (by norm_num), norm_one]
  have rep := represent hs hu hb ho
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), show (2 : ℝ) ^ 2 = 4 by norm_num, he] at rep
  obtain ⟨μ, hp, hsup, hm, hms, hg⟩ := rep
  exact ⟨A, μ, ha, hs, hb, ho, hp, hsup, hm, hms, hg⟩

namespace RootLaw

theorem density (h : RootLaw G r n A μ) {t : ℝ} (ht : 0 < t) :
    g A (point t) = (rho μ (4 * n) t : ℂ) := h.transform.positive ht

theorem analytic (h : RootLaw G r n A μ) :
    AnalyticOnNhd ℂ (g A) {z : ℂ | 0 < z.im} ∧
    AnalyticOnNhd ℂ (V μ (4 * n)) {z : ℂ | 0 < z.im} := by
  letI := h.probability
  exact ⟨h.transform.analytic, V_analytic μ _⟩

theorem derivative (h : RootLaw G r n A μ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (V μ (4 * n)) (-(g A z / z)) z := by
  letI := h.probability
  rw [← neg_div]
  exact h.transform.derivative hz

end RootLaw
end Virial.Spectral
