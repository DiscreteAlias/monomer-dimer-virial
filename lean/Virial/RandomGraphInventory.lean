import Virial.RandomLogCoupling

/-!
# Graph maxima from a growing cycle inventory

The comparison holds simultaneously at every order in the prefix. The
contribution of orders beyond the cutoff is kept explicit. If that tail
is small enough, every maximizing order is near the inventory maximum.
-/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching
variable {n r m k : ℕ} {c : ℝ}

def graphFromCounts (n r : ℕ) (z : ℕ → ℝ) (k : ℕ) : ℝ :=
  |cycleTarget r z k| / coeff n (dRef n r) k

def graphBeyond (m : ℕ) (p : Pairing n r) : ℝ :=
  ∑ k ∈ Icc (m+1) n, 2 * k * |coeff n (sampleLog p) k|

def graphAtZero (p : Pairing n r) : ℕ → ℝ :=
  relativeAt (graphSeq n r (matchingCount (pairGraph p))) (dRef n r) 0

def fullGraphError (p : Pairing n r) : ℝ :=
  maxError n (graphSeq n r (matchingCount (pairGraph p))) (dRef n r)

def GraphComparison (m : ℕ) (p : Pairing n r) (z : ℕ → ℝ) (e : ℝ) : Prop :=
  let A := graphFromCounts n r z
  let G := orderMax m A
  let E := fullGraphError p
  let T := graphBeyond m p
  (∀ k, 2 ≤ k → k ≤ m → |graphAtZero p k - A k| ≤ e) ∧
    G - e ≤ E ∧ E ≤ max (G+e) T ∧
    (T < G-e → ∀ k, 2 ≤ k → k ≤ n → graphAtZero p k = E →
      k ≤ m ∧ G - A k ≤ 2*e)

theorem graphAtZero_eq (hr : 3 ≤ r) {p : Pairing n r} (hp : SimplePair p)
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    graphAtZero p k = orderError n (sampleLog p) (dRef n r) k := by
  have hg := matchingCount_pos (by omega : 0 < r) (simplePair_iff_regular.mp hp)
  unfold graphAtZero sampleLog logError
  apply relativeAt_orderError hkn (margin_pos (by omega : 2 ≤ r) hk
    (by omega : 0+k ≤ n) (Or.inl rfl))
  rw [diff_graphSeq (by omega : 0 < r) hg hk (by omega), add_sub_cancel_left]

theorem graph_inventory_comparison (hr : 3 ≤ r) {p : Pairing n r} (hp : SimplePair p)
    (h₂ : 2 ≤ m) (hm : m ≤ n) {z : ℕ → ℝ} {e : ℝ}
    (hd : 2 * (m:ℝ) * prefixDistance m p z ≤ e) : GraphComparison m p z e := by
  let A := graphFromCounts n r z
  let F := fun i => coeff n (sampleLog p) i - cycleTarget r z i
  have h₀ : 2 ≤ r := by omega
  have hx (i : ℕ) (hi : 2 ≤ i) (him : i ≤ m) : |graphAtZero p i - A i| ≤ e := by
    have hin := him.trans hm
    have hu := coeff_margin_pos h₀ hi hin (Or.inl rfl)
    have h := graph_order_bound h₀ hi hin (gridLift n n F)
    rw [orderError,gridLift_coeff le_rfl F hin] at h
    rw [graphAtZero_eq hr hp hi hin,orderError]
    unfold A graphFromCounts
    rw [← sub_div, abs_div, abs_of_pos hu]
    refine (div_le_div_of_nonneg_right (abs_abs_sub_abs_le _ _) hu.le).trans (h.trans ?_)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr him) (by norm_num : (0:ℝ) ≤ 2))
      (abs_le_truncMass him F) (abs_nonneg _) (by positivity)).trans hd
  have ht (i : ℕ) (hi : m < i) (hin : i ≤ n) : graphAtZero p i ≤ graphBeyond m p := by
    rw [graphAtZero_eq hr hp (h₂.trans hi.le) hin]
    unfold graphBeyond
    exact (graph_order_bound h₀ (h₂.trans hi.le) hin (sampleLog p)).trans
      (single_le_sum (f := fun j : ℕ => 2 * (j:ℝ) * |coeff n (sampleLog p) j|)
        (fun _ _ => by positivity) (mem_Icc.mpr ⟨hi,hin⟩))
  obtain ⟨j,hj,hjn,ha,h⟩ := orderMax_attained (h₂.trans hm)
    (orderError n (sampleLog p) (dRef n r))
  obtain ⟨k,hk,hkm,hb,h'⟩ := orderMax_attained h₂ A
  have he : fullGraphError p = graphAtZero p j := by
    have hg := matchingCount_pos (by omega : 0 < r) (simplePair_iff_regular.mp hp)
    rw [fullGraphError,(matching_maxima (h₂.trans hm) h₀ hg).1,graphAtZero_eq hr hp hj hjn]
    exact ha
  have hl : orderMax m A - e ≤ fullGraphError p := by
    have h₁ : graphAtZero p k ≤ graphAtZero p j := by
      rw [graphAtZero_eq hr hp hk (hkm.trans hm),graphAtZero_eq hr hp hj hjn]
      exact h k hk (hkm.trans hm)
    rw [hb,he]
    linarith only [h₁,(abs_le.mp (hx k hk hkm)).1]
  change (∀ i, 2 ≤ i → i ≤ m → |graphAtZero p i - A i| ≤ e) ∧
    orderMax m A - e ≤ fullGraphError p ∧ fullGraphError p ≤ max (orderMax m A+e) (graphBeyond m p) ∧
    (graphBeyond m p < orderMax m A-e → ∀ i, 2 ≤ i → i ≤ n → graphAtZero p i = fullGraphError p →
      i ≤ m ∧ orderMax m A - A i ≤ 2*e)
  refine ⟨hx,hl,?_,?_⟩
  · rw [he]
    by_cases h'j : j ≤ m
    · refine le_max_of_le_left ?_
      change graphAtZero p j ≤ orderMax m A + e
      rw [hb]
      linarith only [h' j hj h'j,(abs_le.mp (hx j hj h'j)).2]
    · exact le_max_of_le_right (ht j (lt_of_not_ge h'j) hjn)
  · intro hgap i hi hin hie
    have him : i ≤ m := by
      by_contra! hmi
      have hle := ht i hmi hin
      rw [hie] at hle
      exact (not_lt.mpr (hl.trans hle)) hgap
    refine ⟨him,?_⟩
    change orderMax m A - A i ≤ 2*e
    linarith only [hl,hie,(abs_le.mp (hx i hi him)).2]

/-- The error bound through the cutoff is O(m^5/n) with no distributional
assumption on the observed cycle counts. -/
theorem graph_inventory_approximation (hr : 3 ≤ r) (hc : 0 < c)
    (hu : c < 1 / Real.log ((r:ℝ)-1)) {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, 1-δ < simpleProb n r (fun p =>
      GraphComparison (logCut c n) p (circuitCount p) (K * ((logCut c n:ℝ)^5 / n))) := by
  obtain ⟨K,hK,hg⟩ := logarithmic_inventory hr hc hu hd
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [hg,smallCut_eventually r hc,(logCut_grows hc).eventually
    (eventually_ge_atTop 2)] with n hn hs hm
  refine hn.trans_le (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity))
    (by unfold pairingFraction; positivity))
  intro p hp
  obtain ⟨ha,hs',hb⟩ := mem_eventSet.mp hp
  have hmn : logCut c n ≤ n := by have h := hs.half; omega
  refine mem_eventSet.mpr ⟨ha,hs',graph_inventory_comparison hr hs' hm hmn ?_⟩
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 * (logCut c n:ℝ))).trans_eq ?_
  unfold prefixRate
  ring

end Virial.RandomMatching
