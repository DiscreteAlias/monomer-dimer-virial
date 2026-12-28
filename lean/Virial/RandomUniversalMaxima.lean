import Virial.RandomUniversalBeyond
import Virial.RandomVirialWeights

/-!
# Approximation of both full maxima using the same measured cycle counts

For every fixed degree r ≥ 3 the permitted logarithmic cutoffs satisfy
1 / log r < c < 1 / log (r-1). This comparison is unconditional under
the uniform simple labelled law.
-/

noncomputable section
open Filter Topology
namespace Virial.RandomMatching

variable {r n m : ℕ} {c : ℝ}

private theorem graph_comparison_close {p : Pairing n r} {z : ℕ → ℝ}
    {e a : ℝ} (hr : 2 ≤ r) (hm : 2 ≤ m) (hn : m ≤ n)
    (h : GraphComparison m p z e) (he : e < a) (ht : graphBeyond m p < a) :
    |fullGraphError p - orderMax m (graphFromCounts n r z)| < a := by
  let G := orderMax m (graphFromCounts n r z)
  have h₀ : 0 ≤ G := by
    obtain ⟨k,hk,hu,hg,_⟩ := orderMax_attained hm (graphFromCounts n r z)
    unfold G
    rw [hg,graphFromCounts]
    exact div_nonneg (abs_nonneg _) (coeff_margin_pos hr hk (hu.trans hn) (Or.inl rfl)).le
  have h₁ : G - e ≤ fullGraphError p := h.2.1
  have h₂ : fullGraphError p ≤ max (G + e) (graphBeyond m p) := h.2.2.1
  have h₃ : fullGraphError p < G + a :=
    h₂.trans_lt (max_lt (by linarith) (by linarith))
  change |fullGraphError p - G| < a
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem full_graph_inventory (hr : 3 ≤ r) (hc : 1 < c * Real.log r)
    (hu : c < 1 / Real.log ((r:ℝ)-1)) {δ a : ℝ} (hd : 0 < δ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, 1-δ < simpleProb n r (fun p =>
      |fullGraphError p - orderMax (logCut c n) (graphFromCounts n r (circuitCount p))| /
        graphScale r n < a) := by
  have hr' : (2:ℝ) < r := by exact_mod_cast (show 2 < r by omega)
  have hc₀ := slope_pos_of_center hr' hc
  obtain ⟨K,hK,hg⟩ := graph_inventory_approximation hr hc₀ hu (by positivity : 0 < δ/2)
  have he := (graph_prefix_negligible hr' hc₀ 5).const_mul K
  rw [mul_zero] at he
  filter_upwards [hg,graphBeyond_small hr hc (by positivity : 0 < δ/2) ha,
    he.eventually (gt_mem_nhds ha),eventually_ge_atTop r,
    (logCut_grows hc₀).eventually (eventually_ge_atTop 2),
    smallCut_eventually r hc₀] with n hp ht hkn hn hm hc'
  let P := fun p : Pairing n r => GraphComparison (logCut c n) p (circuitCount p)
    (K * ((logCut c n:ℝ)^5/n))
  let T := fun p : Pairing n r => graphBeyond (logCut c n) p < a * graphScale r n
  let Q := fun p : Pairing n r =>
    |fullGraphError p - orderMax (logCut c n) (graphFromCounts n r (circuitCount p))| /
      graphScale r n < a
  have hs := graphScale_pos hr' n
  have hq := simpleProb_inter_le hn P T Q (by
    intro p _ h₁ h₂
    apply (div_lt_iff₀ hs).mpr
    refine graph_comparison_close (by omega) hm (by have := hc'.half; omega) h₁ ?_ h₂
    apply (div_lt_iff₀ hs).mp
    rw [mul_div_assoc]
    exact hkn)
  change 1-δ/2 < simpleProb n r P at hp
  change 1-δ/2 < simpleProb n r T at ht
  change 1-δ < simpleProb n r Q
  linarith only [hp,ht,hq]

theorem full_joint_inventory (hr : 3 ≤ r) (hc : 1 < c * Real.log r)
    (hu : c < 1 / Real.log ((r:ℝ)-1)) {δ a : ℝ} (hd : 0 < δ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, 1-δ < simpleProb n r (fun p =>
      |fullGraphError p - orderMax (logCut c n) (graphFromCounts n r (circuitCount p))| /
        graphScale r n < a ∧
      |fullVirial p - virialPrefix r (logCut c n) (circuitCount p)| < a) := by
  have hr' : (2:ℝ) < r := by exact_mod_cast (show 2 < r by omega)
  have hc₀ := slope_pos_of_center hr' hc
  filter_upwards [eventually_ge_atTop r, full_graph_inventory hr hc hu
    (by positivity : 0 < δ/2) ha, virial_prefix_approximation hr hc₀ hu ha
      (by positivity : 0 < δ/2)] with n hn h₁ h₂
  let P := fun p : Pairing n r =>
    |fullGraphError p - orderMax (logCut c n) (graphFromCounts n r (circuitCount p))| /
      graphScale r n < a
  let Q := fun p : Pairing n r =>
    |fullVirial p - virialPrefix r (logCut c n) (circuitCount p)| < a
  have h := simpleProb_inter_le hn P Q (fun p => P p ∧ Q p) (fun _ _ hp hq => ⟨hp,hq⟩)
  change 1-δ/2 < simpleProb n r P at h₁
  change 1-δ/2 < simpleProb n r Q at h₂
  change 1-δ < simpleProb n r (fun p => P p ∧ Q p)
  linarith only [h₁,h₂,h]

end Virial.RandomMatching
