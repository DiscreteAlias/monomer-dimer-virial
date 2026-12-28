import Virial.RandomUniversalLevels
import Virial.RandomCriticalMoments

/-!
# A linear range at every subcritical weight

For any fixed degree r ≥ 3 and 1 ≤ S with S θᵣ < 1, choose a positive
integer d so that the logarithmic Newton coefficients are tight at
weight S through n/d, in the uniform simple labelled law.
-/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching

def BlockTight (r : ℕ) (S : ℝ) (L : ℕ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop,
    1-δ < fraction n r (fun A => logBlock r S (L n) A ≤ M)

namespace SmallLevels

theorem finite_log_bound_on_prefix {n m L : ℕ} {R S M : ℝ}
    (hR : 1 ≤ R) (hS : R < S) (hM : 0 ≤ M) (hmL : m ≤ L) (hLn : L ≤ n)
    (hm : (R/S)^m * (M * Real.exp M) ≤ 1/2)
    (f A : ℕ → ℝ) (ha : ∀ i, i ≤ L → A i = Real.exp (f i))
    (hf : wt n S A ≤ M) (hp : wt n S (truncNewton m f) ≤ M) :
    ∑ j ∈ range (L+1), R^j * |coeff n f j| ≤ M + 2 := by
  let P := truncNewton m f
  let G := fun i => A i * Real.exp (-P i)
  have hs := hR.trans hS.le
  have hr := zero_le_one.trans hR
  have hz : ∀ i, i ≤ m → G i = 1 := by
    intro i hi
    dsimp [G, P]
    rw [ha i (hi.trans hmL), truncNewton_eval hi, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hg : wt n S G ≤ M * Real.exp M := by
    refine (wt_mul_le n hs _ _).trans (mul_le_mul hf ?_
      (wt_nonneg n (zero_le_one.trans hs) _) hM)
    apply (wt_exp_le n hs _).trans
    rw [wt_neg_eq]
    exact Real.exp_le_exp.mpr hp
  have ht : wt n R (fun i => G i - 1) ≤ 1/2 := by
    have hs' := zero_le_one.trans hs
    exact (weighted_tail hR hS G hz).trans
      ((mul_le_mul_of_nonneg_left hg (pow_nonneg (div_nonneg hr hs') m)).trans hm)
  let H := fun i => P i + Real.log (1 + (G i - 1))
  have he : ∀ i, i ≤ L → f i = H i := by
    intro i hi
    dsimp [H]
    rw [show 1 + (G i - 1) = G i by ring]
    dsimp [G]
    rw [ha i hi, ← Real.exp_add, Real.log_exp]
    ring
  calc
    _ = ∑ j ∈ range (L+1), R^j * |coeff n H j| := by
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range_succ_iff.mp hj
      have he' : diff j f 0 = diff j H 0 := diff_congr fun i _ hi => he i (by omega)
      rw [coeff, coeff, he']
    _ ≤ wt n R H := sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.succ_le_succ hLn)) (fun _ _ _ => by positivity)
    _ ≤ _ := (wt_add_le n hr _ _).trans (add_le_add
      ((wt_change_weight n hr hS.le P).trans hp) (wt_log_le n hR _ ht))

private theorem block_inter_le (n r : ℕ) (P Q : Adj n → Prop) :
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

theorem block_tight {q d : ℕ} {R S : ℝ} (h : Window q S d) (hR : 1 ≤ R) (hS : R < S)
    (hb : FixedBlocks (q+1) S) : BlockTight (q+1) R (fun n => n / d) := by
  intro δ hd
  obtain ⟨C, hC, hc'⟩ := projection_tight h (δ/2) (by positivity)
  obtain ⟨B₀, _, hb'⟩ := hb (δ/2) (by positivity)
  let M := max C B₀
  have hM : 0 ≤ M := hC.trans (le_max_left _ _)
  have hsp := (zero_lt_one.trans_le hR).trans hS
  have ht : Tendsto (fun m : ℕ => (R/S)^m * (M * Real.exp M)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (zero_le_one.trans hR) hsp.le) ((div_lt_one hsp).mpr hS)).mul_const
        (M * Real.exp M)
  obtain ⟨b,hm⟩ := (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).exists
  refine ⟨M + 2, by positivity, ?_⟩
  filter_upwards [hc', hb' b, eventually_ge_atTop (b * d)] with n hn hn' hbn
  have hmn : b ≤ n / d := (Nat.le_div_iff_mul_le h.pos).mpr hbn
  let P := fun A : Adj n => wt n S (projection q d A) ≤ C
  let Q := fun A : Adj n => logBlock (q+1) S b A ≤ B₀
  have hgood : 1-δ < fraction n (q+1) (fun A => P A ∧ Q A) := by
    change 1-δ/2 < fraction n (q+1) P at hn
    change 1-δ/2 < fraction n (q+1) Q at hn'
    linarith only [hn, hn', block_inter_le n (q+1) P Q]
  refine hgood.trans_le (fraction_mono ?_)
  intro A hA hgood'
  have hLn := Nat.div_le_self n d
  refine finite_log_bound_on_prefix hR hS hM hmn hLn hm.le
    (logError (q+1) A) (projection q d A) ?_ (hgood'.1.trans (le_max_left _ _)) ?_
  · intro i hi
    have hq : 2 ≤ q := by exact_mod_cast h.degree
    rw [projection_eq hq A hi]
    have hr : 0 < q+1 := by omega
    exact (Real.exp_log (div_pos (matchingCount_pos hr hA i (hi.trans hLn))
      (pairingMean_pos hr (hi.trans hLn)))).symm
  · rw [wt_truncNewton (hmn.trans hLn)]
    exact hgood'.2.trans (le_max_right _ _)

end SmallLevels

/-- The denominator d may depend on the fixed degree and weight, and is
independent of the tolerance and graph size. -/
theorem subcritical_logBlock {r : ℕ} {S : ℝ} (hr : 3 ≤ r) (hs : 1 ≤ S)
    (hu : S * latticeTheta r < 1) :
    ∃ d : ℕ, 0 < d ∧ BlockTight r S (fun n => n / d) := by
  have ht := latticeTheta_pos (by exact_mod_cast (show 2 < r by omega) : (2:ℝ) < r)
  obtain ⟨U,hSU,hU⟩ := exists_between ((lt_div_iff₀ ht).mpr hu)
  have hsU := hs.trans hSU.le
  have h₀ := zero_le_one.trans hsU
  have hU' := (lt_div_iff₀ ht).mp hU
  have hf := fixedBlocks_of_moments h₀ (subcritical_logMoments hr h₀ hU')
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hq : (2:ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
  have hx : U * ((1 + Real.sqrt q) / ((q:ℝ)+1)) < 1 := by
    simpa only [latticeTheta, Nat.cast_succ, add_sub_cancel_right] using hU'
  obtain ⟨d,hd⟩ := SmallLevels.window_exists hq hsU hx
  exact ⟨d,hd.pos,SmallLevels.block_tight hd hs hSU hf⟩

end Virial.RandomMatching
