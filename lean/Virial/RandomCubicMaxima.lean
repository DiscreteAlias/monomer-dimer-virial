import Virial.RandomStrongBeyond
import Virial.RandomVirialPoisson
import Virial.RandomHalfLengths

/-!
# Joint approximation of the two full maxima in degree three

Both statistics are functions of the same measured inventory up to an
error negligible on their respective scales. This first assertion is
unconditional. The second replaces that inventory by independent Poisson
counts using a stated half-length probability estimate.
-/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching

def graphPrefix (n r m : ℕ) (z : ℕ → ℝ) :=
  orderMax m (graphFromCounts n r z)

theorem graphPrefix_nonneg {n r m : ℕ} (hr : 2 ≤ r) (hm : 2 ≤ m) (hn : m ≤ n)
    (z : ℕ → ℝ) : 0 ≤ graphPrefix n r m z := by
  obtain ⟨k,hk,hu,he,_⟩ := orderMax_attained hm (graphFromCounts n r z)
  rw [graphPrefix,he,graphFromCounts]
  exact div_nonneg (abs_nonneg _) (coeff_margin_pos hr hk (hu.trans hn) (Or.inl rfl)).le

theorem graphPrefix_error {n r m : ℕ} {p : Pairing n r} {z : ℕ → ℝ}
    {e a : ℝ} (hr : 2 ≤ r) (hm : 2 ≤ m) (hn : m ≤ n)
    (h : GraphComparison m p z e) (he : e < a) (ht : graphBeyond m p < a) :
    |fullGraphError p - graphPrefix n r m z| < a := by
  have h₀ := graphPrefix_nonneg hr hm hn z
  have h₁ : graphPrefix n r m z - e ≤ fullGraphError p := h.2.1
  have h₂ : fullGraphError p ≤ max (graphPrefix n r m z + e) (graphBeyond m p) := h.2.2.1
  have h₃ : fullGraphError p < graphPrefix n r m z + a :=
    h₂.trans_lt (max_lt (by linarith) (by linarith))
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

private theorem cubicSlope_bound : cubicSlope < 1 / Real.log ((↑(3:ℕ):ℝ)-1) := by
  simpa only [Nat.cast_ofNat] using cubicSlope_range.2.2

theorem cubic_full_graph {δ a : ℝ} (hd : 0 < δ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, 1-δ < simpleProb n 3 (fun p =>
      |fullGraphError p - graphPrefix n 3 (cubicCut n) (circuitCount p)| /
        graphScale 3 n < a) := by
  obtain ⟨K,hK,hg⟩ := graph_inventory_approximation (le_refl 3)
    cubicSlope_pos cubicSlope_bound (by positivity : 0 < δ/2)
  have he := (cubic_prefix_negligible 5).const_mul K
  rw [mul_zero] at he
  filter_upwards [hg,cubic_graphBeyond (by positivity : 0 < δ/2) ha,
    he.eventually (gt_mem_nhds ha),eventually_ge_atTop 3,
    (logCut_grows cubicSlope_pos).eventually (eventually_ge_atTop 2),
    smallCut_eventually 3 cubicSlope_pos] with n hp ht hkn hn hm hc
  let P := fun p : Pairing n 3 => GraphComparison (cubicCut n) p (circuitCount p)
    (K * ((cubicCut n:ℝ)^5/n))
  let T := fun p : Pairing n 3 => graphBeyond (cubicCut n) p < a * graphScale 3 n
  let Q := fun p : Pairing n 3 =>
    |fullGraphError p - graphPrefix n 3 (cubicCut n) (circuitCount p)| / graphScale 3 n < a
  have hs := graphScale_pos (by norm_num : (2:ℝ) < 3) n
  have hq := simpleProb_inter_le hn P T Q (by
    intro p _ h₁ h₂
    apply (div_lt_iff₀ hs).mpr
    refine graphPrefix_error (by decide) hm (by have := hc.half; unfold cubicCut; omega) h₁ ?_ h₂
    apply (div_lt_iff₀ hs).mp
    rw [mul_div_assoc]
    exact hkn)
  change 1-δ/2 < simpleProb n 3 P at hp
  change 1-δ/2 < simpleProb n 3 T at ht
  change 1-δ < simpleProb n 3 Q
  linarith only [hp,ht,hq]

def cubicApprox {n : ℕ} (a : ℝ) (p : Pairing n 3) (z : ℕ → ℝ) : Prop :=
  |fullGraphError p - graphPrefix n 3 (cubicCut n) z| / graphScale 3 n < a ∧
  |fullVirial p - virialPrefix 3 (cubicCut n) z| < a

/-- Joint comparison on the original probability space, including all orders. -/
theorem cubic_joint_inventory {δ a : ℝ} (hd : 0 < δ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, 1-δ < simpleProb n 3 (fun p => cubicApprox a p (circuitCount p)) := by
  filter_upwards [eventually_ge_atTop 3, cubic_full_graph (by positivity : 0 < δ/2) ha,
    virial_prefix_approximation (le_refl 3) cubicSlope_pos cubicSlope_bound ha
      (by positivity : 0 < δ/2)] with n hn h₁ h₂
  let P := fun p : Pairing n 3 =>
    |fullGraphError p - graphPrefix n 3 (cubicCut n) (circuitCount p)| / graphScale 3 n < a
  let Q := fun p : Pairing n 3 =>
    |fullVirial p - virialPrefix 3 (cubicCut n) (circuitCount p)| < a
  have h := simpleProb_inter_le hn P Q (fun p => cubicApprox a p (circuitCount p))
    (fun _ _ hp hq => ⟨hp,hq⟩)
  change 1-δ/2 < simpleProb n 3 P at h₁
  change 1-δ/2 < simpleProb n 3 Q at h₂
  linarith only [h₁,h₂,h]

namespace Inventory
variable {n r : ℕ}

theorem graphPrefix_extend (p : Pairing n r) (m : ℕ) :
    graphPrefix n r m (extend (observed m p)) = graphPrefix n r m (circuitCount p) := by
  unfold graphPrefix orderMax
  apply congrArg sSup
  ext x
  simp only [Set.mem_setOf_eq]
  refine exists_congr fun i => and_congr_right fun _ => and_congr_right fun hi => ?_
  unfold graphFromCounts
  rw [cycleTarget_congr (c := extend (observed m p)) (d := circuitCount p)
    (j := i) r (fun j hj => extend_observed p j (hj.trans hi))]

/-- An eventual bound of the form in Dumitriu–Zhu, Theorem 2.10, suffices.
The count estimate is an explicit hypothesis, for simple graphs with fixed
parts, counting unoriented cycles of lengths 4,6,...,2⌊m/2⌋. -/
theorem cubic_poisson_of_half (C : ℝ)
    (ht : ∀ᶠ n : ℕ in atTop, HalfBound n 3 (cubicCut n) (C * cubicTVRate n)) :
    ∃ J : ∀ n, Table n 3 (cubicCut n),
      (∀ᶠ n in atTop, Marginals (J n) ∧ 1 - C * cubicTVRate n ≤ agreement (J n)) ∧
      (∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
        1 - δ < goodMass (J n) (K * prefixRate n (cubicCut n))) ∧
      ∀ δ a : ℝ, 0 < δ → 0 < a → ∀ᶠ n in atTop,
        1-δ < onMatch (J n) (fun p v => cubicApprox a p (extend v)) := by
  have he : Tendsto (fun n => C * cubicTVRate n) atTop (𝓝 0) := by
    simpa only [mul_zero] using cubicTVRate_tendsto.const_mul C
  have hh : ∀ᶠ n : ℕ in atTop, CountBound n 3 (cubicCut n) (C * cubicTVRate n) := by
    filter_upwards [eventually_ge_atTop 3,ht] with n hn h
    exact countBound_of_half (le_refl 3) hn h
  obtain ⟨J,hj,hg⟩ := logarithmic_poisson_of_counts (le_refl 3)
    cubicSlope_pos cubicSlope_bound he hh
  refine ⟨J,hj,hg,?_⟩
  intro δ a hd ha
  filter_upwards [eventually_ge_atTop 3,hj,cubic_joint_inventory (by positivity : 0 < δ/2) ha,
    he.eventually (gt_mem_nhds (by positivity : 0 < δ/2))] with n hn h₁ h₂ h₃
  have h₄ := onMatch_lower hn h₁.1
    (fun p => cubicApprox a p (circuitCount p)) (fun p v => cubicApprox a p (extend v))
    (by intro p; simp only [cubicApprox,graphPrefix_extend,virialPrefix_extend])
  linarith only [h₁.2,h₂,h₃,h₄]

end Inventory
end Virial.RandomMatching
