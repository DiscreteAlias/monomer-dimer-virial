import Virial.RandomGraphStream
import Virial.RandomWeightedTransfer

/-!
# One coupling for all graph sizes and the entire Poisson sequence

A single probability measure realizes the graph laws for all sufficiently
large sizes, with one infinite Poisson sequence. No assertion of independence
between graphs of different sizes is needed.
-/

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical
namespace Virial.RandomMatching.Inventory

variable {n m r : ℕ} {c : ℝ}

structure CommonLaw (hr : 3 ≤ r) (μ : Measure (JointSpace c)) : Prop where
  probability : IsProbabilityMeasure μ
  poisson : μ.map Prod.fst = stream hr
  graphs : ∀ᶠ n : ℕ in atTop, ∀ P : Adj n → Prop,
    MeasurableSet {w : JointSpace c | P (sampleGraph n w)} ∧
    μ.real {w | P (sampleGraph n w)} = fraction n r P

theorem joint_common (hr : 3 ≤ r) (T : ∀ n, GraphTable n (logCut c n))
    (ht : ∀ᶠ n : ℕ in atTop, GraphMarginals r (T n)) :
    CommonLaw hr (jointLaw hr T) := by
  refine ⟨joint_probability hr T,joint_marginal hr T,?_⟩
  filter_upwards [ht] with n hn
  intro P
  exact ⟨joint_event_measurable (c := c) n (fun A _ => P A),
    (joint_event hr T hn (fun A _ => P A)).trans (hn.graph P)⟩

theorem target_stream_eq (r : ℕ) (z : ℕ → ℕ) {j : ℕ} (hj : j ≤ m) :
    cycleTarget r (extend (streamPrefix m z)) j = cycleTarget r (fun i => z i) j := by
  apply cycleTarget_congr
  intro i hi
  rw [extend,dif_pos (hi.trans hj)]
  rfl

def commonError (r m : ℕ) (A : Adj n) (z : ℕ → ℕ) :=
  ∑ j ∈ range (m+1), |coeff n (logError r A) j - cycleTarget r (fun i => z i) j|

theorem commonError_eq (r m : ℕ) (A : Adj n) (z : ℕ → ℕ) :
    commonError r m A z = coefficientError r A (streamPrefix m z) := by
  refine sum_congr rfl fun j hj => ?_
  rw [target_stream_eq r z (mem_range_succ_iff.mp hj)]

/-- One law for all n, with an explicit sum of errors against the
coefficients of the same infinite series. -/
theorem common_logarithmic_coupling (hr : 3 ≤ r) (hc : 0 < c)
    (hu : c < 1 / Real.log ((r:ℝ)-1)) :
    ∃ μ : Measure (JointSpace c), CommonLaw hr μ ∧
      ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        1-δ < μ.real {w |
          graphObserved (logCut c n) (sampleGraph n w) = streamPrefix (logCut c n) w.1 ∧
          commonError r (logCut c n) (sampleGraph n w) w.1 ≤ K * prefixRate n (logCut c n) ∧
          criticalControl r ε (sampleGraph n w) (streamPrefix (logCut c n) w.1)} := by
  obtain ⟨T,ht,h⟩ := graph_critical_coupling hr hc hu
  refine ⟨jointLaw hr T, joint_common hr T ht,?_⟩
  intro δ hd
  obtain ⟨K,hK,hg⟩ := h δ hd
  refine ⟨K,hK,?_⟩
  intro ε he
  filter_upwards [ht,hg ε he] with n hn h₁
  rw [← joint_event hr T hn] at h₁
  simpa only [coefficientControl,commonError_eq,prefixRate,and_assoc] using h₁

end Virial.RandomMatching.Inventory
