import Virial.RandomHitUniform
import Virial.RandomOccupMean

/-!
# Probability of meeting a prescribed stub set

On the pairing space the expected sum over eligible pairs separates
into a sum over all eligible subsets on the left and on the right.
The two sides therefore incur the same union bound.
-/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching

variable {n r : ℕ}

theorem pairAvg_eligible_sum (d : ℕ) (w : EdgeSet n r → EdgeSet n r → ℝ) :
    pairAvg (fun p : Pairing n r => ∑ t ∈ eligiblePairs p d, w t (t.image p)) =
      (∑ t ∈ eligibleSets n r d, ∑ v ∈ eligibleSets n r d, w t v) / ((n*r).choose d : ℝ) := by
  have hD : ((univ : Finset (Fin n × Fin r)).powersetCard d).filter Eligible =
      eligibleSets n r d := by ext; simp [mem_eligibleSets]
  let W (t v : EdgeSet n r) := if Eligible v then w t v else 0
  simp only [eligiblePairs, sum_filter]
  rw [pairAvg_sum _ (fun t (p : Pairing n r) => W t (t.image p)), sum_div]
  refine sum_congr rfl fun t ht => ?_
  have hc := (mem_eligibleSets.mp ht).1
  rw [pairAvg_image t hc (W t)]
  unfold W
  rw [← sum_filter, hD]

theorem hit_left (hn : 0 < n) (hr : 0 < r) (s : EdgeSet n r) (d : ℕ) :
    pairAvg (fun p : Pairing n r => ∑ t ∈ eligiblePairs p d, mark (¬ Disjoint s t)) ≤
      (s.card : ℝ) * d / ((n : ℝ)*r) *
        pairAvg (fun p : Pairing n r => ((eligiblePairs p d).card : ℝ)) := by
  rw [pairAvg_eligible_sum d (fun t _ => mark (¬ Disjoint s t)), pairAvg_eligiblePairs]
  simp only [sum_const, nsmul_eq_mul, ← mul_sum]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Hit.eligible hn hr s d) (by positivity)) (by positivity)).trans_eq ?_
  ring

theorem hit_right (hn : 0 < n) (hr : 0 < r) (s : EdgeSet n r) (d : ℕ) :
    pairAvg (fun p : Pairing n r => ∑ t ∈ eligiblePairs p d, mark (¬ Disjoint s (t.image p))) ≤
      (s.card : ℝ) * d / ((n : ℝ)*r) *
        pairAvg (fun p : Pairing n r => ((eligiblePairs p d).card : ℝ)) := by
  rw [pairAvg_eligible_sum d (fun _ v => mark (¬ Disjoint s v)), pairAvg_eligiblePairs,
    sum_const, nsmul_eq_mul]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Hit.eligible hn hr s d) (by positivity)) (by positivity)).trans_eq ?_
  ring

theorem hit_fixed (hn : 0 < n) (hr : 0 < r) (s t : EdgeSet n r) :
    pairAvg (fun p : Pairing n r => mark (¬ Disjoint s (t.image p))) ≤
      (s.card : ℝ) * t.card / ((n : ℝ)*r) := by
  let D := (univ : Finset (Fin n × Fin r)).powersetCard t.card
  have hd (v : EdgeSet n r) (hv : v ∈ D) : v.card = t.card := (mem_powersetCard.mp hv).2
  have hs (v : EdgeSet n r) (hv : v ∈ D) (x y : Fin n × Fin r) :
      v.image (Hit.exchange x y) ∈ D :=
    mem_powersetCard.mpr ⟨subset_univ _, (card_image_of_injective _
      (Hit.exchange x y).injective).trans (hd v hv)⟩
  have hc : D.card = (n*r).choose t.card := by simp [D, card_powersetCard]
  have hp : (0 : ℝ) < D.card :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨t, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩)
  rw [pairAvg_image t rfl (fun v => mark (¬ Disjoint s v)), ← hc, div_le_iff₀ hp]
  exact Hit.uniform hn hr hd hs s

end Virial.RandomMatching
