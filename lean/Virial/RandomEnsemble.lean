import Virial.RandomAdjacency
import Virial.RandomComparison

/-! One exceptional set controls the entire triangle in the uniform fixed-side law. -/
noncomputable section
open Finset Filter Topology
open scoped Classical

namespace Virial.RandomMatching

def graphs (n r : ℕ) : Finset (Adj n) := univ.filter (Regular r)

theorem mem_graphs {n r : ℕ} {A : Adj n} : A ∈ graphs n r ↔ Regular r A := by
  simp [graphs]

theorem graphs_nonempty {n r : ℕ} (hrn : r ≤ n) : (graphs n r).Nonempty := by
  obtain ⟨A,hA⟩ := exists_regular hrn
  exact ⟨A,mem_graphs.mpr hA⟩

/-- Uniform probability on simple r-regular bipartite graphs on two specified sides. -/
def fraction (n r : ℕ) (P : Adj n → Prop) : ℝ :=
  (((graphs n r).filter P).card : ℝ) / (graphs n r).card

theorem fraction_le_one (n r : ℕ) (P : Adj n → Prop) : fraction n r P ≤ 1 := by
  unfold fraction
  exact div_le_one_of_le₀ (by exact_mod_cast card_filter_le (graphs n r) P) (by positivity)

theorem fraction_mono {n r : ℕ} {P Q : Adj n → Prop}
    (h : ∀ A, Regular r A → P A → Q A) : fraction n r P ≤ fraction n r Q := by
  unfold fraction
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hs : (graphs n r).filter P ⊆ (graphs n r).filter Q := by
    intro A hA
    obtain ⟨ha, hp⟩ := mem_filter.mp hA
    exact mem_filter.mpr ⟨ha, h A (mem_graphs.mp ha) hp⟩
  exact_mod_cast card_le_card hs

/-- Boundedness in probability of a weighted sum of absolute Newton coefficients.
The weight R must be fixed independently of n. -/
def Tight (r : ℕ) (R : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop,
    1 - δ < fraction n r (fun A => wt n R (residual n r (matchingCount A)) ≤ M)

theorem tight_implies_typical {r : ℕ} {R : ℝ} (ht : Tight r R)
    (P : ∀ n, Adj n → Prop)
    (h : ∀ M : ℝ, 0 ≤ M → ∀ᶠ n : ℕ in atTop, ∀ A : Adj n, Regular r A →
      wt n R (residual n r (matchingCount A)) ≤ M → P n A) :
    Tendsto (fun n => fraction n r (P n)) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨M, hM, hg⟩ := ht (1-a) (sub_pos.mpr ha)
    filter_upwards [hg, h M hM] with n hn hn'
    rw [sub_sub_cancel] at hn
    exact hn.trans_le (fraction_mono hn')
  · intro a ha
    exact Eventually.of_forall fun n => (fraction_le_one n r (P n)).trans_lt ha

/-- Uniform relative convergence on the full triangle from one tightness estimate. -/
theorem relative_of_tight {r : ℕ} {R ε : ℝ} (hr : 3 ≤ r) (hR : 1 < R)
    (ht : Tight r R) (he : 0 < ε) :
    Tendsto (fun n => fraction n r (fun A => BothClose n r ε (matchingCount A)))
      atTop (𝓝 1) := by
  apply tight_implies_typical ht (fun n A => BothClose n r ε (matchingCount A))
  intro M hM
  filter_upwards [bothClose_of_bound hR hM he (show 2 ≤ r by omega)] with n hn
  exact fun A hA => hn (matchingCount A) (matchingCount_pos (by omega) hA)

/-- Joint graph and virial positivity, conditional on the norm estimate. -/
theorem simultaneous_of_tight {r : ℕ} {R : ℝ} (hr : 3 ≤ r) (hR : 1 < R)
    (ht : Tight r R) :
    Tendsto (fun n => fraction n r (fun A => BothPositive n r (matchingCount A)))
      atTop (𝓝 1) := by
  apply tight_implies_typical ht (fun n A => BothPositive n r (matchingCount A))
  intro M hM
  filter_upwards [bothClose_of_bound hR hM zero_lt_one (show 2 ≤ r by omega),
    eventually_gt_atTop (0 : ℕ)] with n hn hn'
  intro A hA hw
  have H := hn (matchingCount A) (matchingCount_pos (by omega) hA) hw
  exact H.positive hn' (by omega) (matchingCount_zero A) (matchingCount_one hA)

end Virial.RandomMatching
