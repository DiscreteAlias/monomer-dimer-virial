import Virial.RandomStrongLevels

/-!
# Extending the initial block of cubic logarithms

Given a common bound at weight 1241/1000 on fixed log prefixes, the
unconditional estimate on the level projection controls the logarithm
through n / 1000000 at weight 31/25. The projection only needs to
match the exponential on the initial segment.
-/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching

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

def CubicBlockTight (S : ℝ) (L : ℕ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop,
    1-δ < fraction n 3 (fun A => logBlock 3 S (L n) A ≤ M)

private theorem cubic_fraction_inter_le (n r : ℕ) (P Q : Adj n → Prop) :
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

theorem cubic_logBlock_tight (hb : FixedBlocks 3 (1241/1000)) :
    CubicBlockTight (31/25) (fun n => n / 1000000) := by
  intro δ hd
  obtain ⟨C, hC, hc'⟩ := cubic_projection_tight (δ/2) (by positivity)
  obtain ⟨B₀, _, hb'⟩ := hb (δ/2) (by positivity)
  let M := max C B₀
  have hM : 0 ≤ M := hC.trans (le_max_left _ _)
  let R := (31:ℝ)/25
  let S := (1241:ℝ)/1000
  have hR : 1 ≤ R := by norm_num [R]
  have hS : R < S := by norm_num [R,S]
  have hsp := (zero_lt_one.trans_le hR).trans hS
  have ht : Tendsto (fun m : ℕ => (R/S)^m * (M * Real.exp M)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (zero_le_one.trans hR) hsp.le) ((div_lt_one hsp).mpr hS)).mul_const
        (M * Real.exp M)
  obtain ⟨b,hm⟩ := (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).exists
  refine ⟨M + 2, by positivity, ?_⟩
  filter_upwards [hc', hb' b, eventually_ge_atTop (b * 1000000)] with n hn hn' hbn
  have hmn : b ≤ n / 1000000 := by omega
  let P := fun A : Adj n => wt n S (cubicProjection A) ≤ C
  let Q := fun A : Adj n => logBlock 3 S b A ≤ B₀
  have hgood : 1-δ < fraction n 3 (fun A => P A ∧ Q A) := by
    change 1-δ/2 < fraction n 3 P at hn
    change 1-δ/2 < fraction n 3 Q at hn'
    linarith only [hn, hn', cubic_fraction_inter_le n 3 P Q]
  refine hgood.trans_le (fraction_mono ?_)
  intro A hA h
  have hLn : n / 1000000 ≤ n := by omega
  refine finite_log_bound_on_prefix hR hS hM hmn hLn hm.le
    (logError 3 A) (cubicProjection A) ?_ (h.1.trans (le_max_left _ _)) ?_
  · intro i hi
    rw [cubicProjection_eq A hi]
    have hr : 0 < (3:ℕ) := by norm_num
    exact (Real.exp_log (div_pos (matchingCount_pos hr hA i (hi.trans hLn))
      (pairingMean_pos hr (hi.trans hLn)))).symm
  · rw [wt_truncNewton (hmn.trans hLn)]
    exact h.2.trans (le_max_right _ _)

end Virial.RandomMatching
