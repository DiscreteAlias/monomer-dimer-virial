import Virial.RandomEnsemble
import Virial.RandomLog

/-!
A sufficient probabilistic condition involving the original counts and
fixed finite blocks of logarithmic coefficients. The block length is chosen
before taking n to infinity. No probability limit with growing orders appears
in either hypothesis on the logarithm.
-/

noncomputable section
open Filter Topology Finset
open scoped Classical

namespace Virial.RandomMatching

def normalized {n : ℕ} (r : ℕ) (A : Adj n) (i : ℕ) : ℝ :=
  matchingCount A i / pairingMean n r i

def logError {n : ℕ} (r : ℕ) (A : Adj n) : ℕ → ℝ := residual n r (matchingCount A)

def logBlock {n : ℕ} (r : ℕ) (S : ℝ) (m : ℕ) (A : Adj n) : ℝ :=
  ∑ j ∈ range (m+1), S^j * |coeff n (logError r A) j|

/-- Tightness before taking logs. -/
def CountsBound (r : ℕ) (S : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop,
    1-δ < fraction n r (fun A => wt n S (normalized r A) ≤ M)

/-- For each tolerance a single bound works for every fixed block, with
a starting sample size that may depend arbitrarily on the block. -/
def FixedBlocks (r : ℕ) (S : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
    1-δ < fraction n r (fun A => logBlock r S m A ≤ M)

private theorem fraction_inter_le (n r : ℕ) (P Q : Adj n → Prop) :
    fraction n r P + fraction n r Q ≤ fraction n r (fun A => P A ∧ Q A) + 1 := by
  let D := fun P : Adj n → Prop => ((graphs n r).filter P).card
  let T := fun A : Adj n => P A ∧ Q A
  change fraction n r P + fraction n r Q ≤ fraction n r T + 1
  have h := card_union_add_card_inter ((graphs n r).filter P) ((graphs n r).filter Q)
  have hsub : (graphs n r).filter P ∪ (graphs n r).filter Q ⊆ graphs n r :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hc : D P + D Q ≤ D T + (graphs n r).card := by
    unfold D
    rw [← h]
    have h₁ := card_le_card hsub
    have h₂ : ((graphs n r).filter P ∩ (graphs n r).filter Q).card = D T := by
      unfold D
      congr 1
      ext A; simp [T]; tauto
    rw [h₂, Nat.add_comm]
    exact Nat.add_le_add_left h₁ _
  change ((D P : ℝ) / (graphs n r).card + (D Q : ℝ) / (graphs n r).card ≤ (D T : ℝ) / (graphs n r).card + 1)
  rw [← add_div]
  refine (div_le_div_of_nonneg_right (show _ ≤
      (D T : ℝ) + (graphs n r).card
      by exact_mod_cast hc) (by positivity)).trans ?_
  rw [add_div]
  exact add_le_add le_rfl (div_le_one_of_le₀ le_rfl (by positivity))

private theorem wt_eq_on_grid {n : ℕ} (R : ℝ) {f g : ℕ → ℝ}
    (h : ∀ i, i ≤ n → f i = g i) : wt n R f = wt n R g := by
  unfold wt
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range_succ_iff.mp hj
  have he : diff j f 0 = diff j g 0 := diff_congr fun i _ hi => h i (by omega)
  rw [coeff, coeff, he]

/-- Transfer fixed-block estimates to all orders. This is the logarithm step. -/
theorem tight_of_blocks {r : ℕ} {S R : ℝ} (hr : 0 < r) (hR : 1 ≤ R) (hS : R < S)
    (hc : CountsBound r S) (hb : FixedBlocks r S) : Tight r R := by
  intro δ hd
  obtain ⟨C, hC, hc'⟩ := hc (δ/2) (by positivity)
  obtain ⟨B₀, _, hb'⟩ := hb (δ/2) (by positivity)
  let M := max C B₀
  have hM : 0 ≤ M := hC.trans (le_max_left _ _)
  have hsp := (zero_lt_one.trans_le hR).trans hS
  have ht : Tendsto (fun m : ℕ => (R/S)^m * (M * Real.exp M)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (zero_le_one.trans hR) hsp.le) ((div_lt_one hsp).mpr hS)).mul_const
        (M * Real.exp M)
  obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).exists
  refine ⟨M + 2, by positivity, ?_⟩
  filter_upwards [hc', hb' m, eventually_ge_atTop m] with n hn hn' hmn
  let P := fun A : Adj n => wt n S (normalized r A) ≤ C
  let Q := fun A : Adj n => logBlock r S m A ≤ B₀
  have hgood : 1-δ < fraction n r (fun A => P A ∧ Q A) := by
    change 1-δ/2 < fraction n r P at hn
    change 1-δ/2 < fraction n r Q at hn'
    linarith only [hn, hn', fraction_inter_le n r P Q]
  refine hgood.trans_le (fraction_mono ?_)
  intro A hA h
  apply finite_log_bound hR hS hM hm.le
  · have he : wt n S (fun i => Real.exp (residual n r (matchingCount A) i)) =
        wt n S (normalized r A) := by
      apply wt_eq_on_grid
      intro i hi
      exact Real.exp_log (div_pos (matchingCount_pos hr hA i hi) (pairingMean_pos hr hi))
    rw [he]
    exact h.1.trans (le_max_left _ _)
  · rw [wt_truncNewton hmn]
    exact h.2.trans (le_max_right _ _)

/-- The full triangle of signs for the uniform distribution from bounds
on normalized counts and on each fixed logarithmic block. -/
theorem simultaneous_of_blocks {r : ℕ} {S : ℝ} (hr : 3 ≤ r) (hs : 1 < S)
    (hc : CountsBound r S) (hb : FixedBlocks r S) :
    Tendsto (fun n => fraction n r (fun A => BothPositive n r (matchingCount A)))
      atTop (𝓝 1) := by
  obtain ⟨R,hR,hS⟩ := exists_between hs
  exact simultaneous_of_tight hr hR (tight_of_blocks (by omega) hR.le hS hc hb)

end Virial.RandomMatching
