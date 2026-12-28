import Virial.RandomOccupMean
import Virial.RandomOccupWeight
import Virial.RandomRecoverPair

/-! One absolute moment controls both exceptional supports and the bias of the
mean column. The two sides of the pairing are averaged exactly. -/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching
open Occupancy

variable {n r e : ℕ}

def rowMass (n r e : ℕ) : ℝ := ∑ s ∈ eligibleSets n r e, |rowWt s|

def loopMass (p : Pairing n r) (e : ℕ) : ℝ :=
  ∑ s ∈ eligiblePairs p e, |rowWt s * rowWt (s.image p)|

theorem rowWt_unit {s : Finset (Fin n × Fin r)} (hs : Eligible s) :
    1 ≤ |rowWt s| := by
  rw [rowWt_support,abs_prod]
  refine le_trans (le_of_eq (by simp : (1:ℝ) = ∏ _i ∈ occupiedRows s, (1:ℝ))) ?_
  refine prod_le_prod (fun _ _ => zero_le_one) (fun i hi => ?_)
  have hd := mem_occupiedRows.mp hi
  have ht : (2:ℝ) ≤ (s.filter (fun a => a.1 = i)).card := by
    exact_mod_cast (show 2 ≤ (s.filter (fun a => a.1 = i)).card by have := hs i; omega)
  exact le_trans (by linarith : (1:ℝ) ≤ -(1 - ((s.filter (fun a => a.1 = i)).card:ℝ)))
    (neg_le_abs _)

theorem loopMass_bounds (p : Pairing n r) (e : ℕ) :
    ((eligiblePairs p e).card:ℝ) ≤ loopMass p e ∧
    |loopCoeff p e - (doublePairs p e).card| ≤ loopMass p e - (doublePairs p e).card := by
  let w := fun s : Finset (Fin n × Fin r) => rowWt s * rowWt (s.image p)
  have hw (s) (hs : s ∈ doublePairs p e) : w s = 1 := weight_double hs
  have hx : (∑ s ∈ doublePairs p e, w s) = (doublePairs p e).card := by
    rw [sum_congr rfl hw]
    simp
  have hy : (∑ s ∈ doublePairs p e, |w s|) = (doublePairs p e).card := by
    rw [sum_congr rfl (show ∀ s ∈ doublePairs p e, |w s| = 1 from fun s hs => by rw [hw s hs,abs_one])]
    simp
  constructor
  · calc
      _ = ∑ _s ∈ eligiblePairs p e, (1:ℝ) := by simp
      _ ≤ _ := by
        refine sum_le_sum fun s hs => ?_
        obtain ⟨_,ha,hb⟩ := mem_eligiblePairs.mp hs
        rw [abs_mul]
        exact one_le_mul_of_one_le_of_one_le (rowWt_unit ha) (rowWt_unit hb)
  · have hb := doublePairs_subset p e
    rw [loopCoeff_eligible]
    change |(∑ s ∈ eligiblePairs p e, w s) - _| ≤
      (∑ s ∈ eligiblePairs p e, |w s|) - _
    conv_lhs => rw [← hx, ← sum_sdiff_eq_sub hb]
    conv_rhs => rw [← hy, ← sum_sdiff_eq_sub hb]
    exact abs_sum_le_sum_abs _ _

theorem pairAvg_loopMass (n r e : ℕ) :
    pairAvg (fun p : Pairing n r => loopMass p e) =
      (rowMass n r e)^2 / ((n*r).choose e : ℝ) := by
  let F := (univ : Finset (Fin n × Fin r)).powersetCard e
  have hsub : eligibleSets n r e ⊆ F := fun s hs =>
    mem_powersetCard.mpr ⟨subset_univ _, (mem_eligibleSets.mp hs).1⟩
  have hx : ∑ t ∈ F, |rowWt t| = rowMass n r e := by
    symm
    refine sum_subset hsub fun t ht hn => ?_
    rw [rowWt_ineligible (fun h => hn (mem_eligibleSets.mpr ⟨(mem_powersetCard.mp ht).2,h⟩)),
      abs_zero]
  have he (p : Pairing n r) : loopMass p e =
      ∑ s ∈ eligibleSets n r e, |rowWt s| * |rowWt (s.image p)| := by
    unfold loopMass
    simp only [abs_mul]
    refine sum_subset (filter_subset _ _) fun s hs hh => ?_
    have hi : ¬ Eligible (s.image p) := fun h => hh (mem_filter.mpr ⟨hs,h⟩)
    rw [rowWt_ineligible hi,abs_zero,mul_zero]
  simp only [he]
  rw [pairAvg_sum (eligibleSets n r e) (fun s (p : Pairing n r) =>
    |rowWt s| * |rowWt (s.image p)|)]
  calc
    _ = ∑ s ∈ eligibleSets n r e, |rowWt s| *
        (rowMass n r e / ((n*r).choose e : ℝ)) := by
      refine sum_congr rfl fun s hs => ?_
      rw [pairAvg_mul, pairAvg_image s (mem_eligibleSets.mp hs).1 (fun t => |rowWt t|), hx]
    _ = _ := by rw [← sum_mul, ← mul_div_assoc, sq]; rfl

def excessMass (n r e : ℕ) : ℝ :=
  ((rowMass n r e)^2 - ((doubleSets n r e).card : ℝ)^2) / ((n*r).choose e : ℝ)

theorem excess_controls (n e : ℕ) (hr : 3 ≤ r) :
    pairAvg (fun p : Pairing n r => ((exceptionalPairs p e).card:ℝ)) ≤ excessMass n r e ∧
    |PowerSeries.coeff e (recoverMean n r) -
        ((doubleSets n r e).card:ℝ)^2 / ((n*r).choose e:ℝ)| ≤ excessMass n r e := by
    have he : excessMass n r e = pairAvg (fun p : Pairing n r =>
        loopMass p e - (doublePairs p e).card) := by
      rw [pairAvg_sub, pairAvg_loopMass, pairAvg_doublePairs, excessMass, sub_div]
    constructor
    · rw [he]
      refine pairAvg_mono fun p => ?_
      rw [exceptionalPairs, card_sdiff_of_subset (doublePairs_subset p e),
        Nat.cast_sub (card_le_card (doublePairs_subset p e))]
      exact sub_le_sub (loopMass_bounds p e).1 le_rfl
    · rw [recoverMean_coeff hr, ← pairAvg_doublePairs, he, ← pairAvg_sub]
      apply abs_le.mpr
      constructor
      · rw [neg_le]
        rw [show -(pairAvg (fun p : Pairing n r => loopCoeff p e - (doublePairs p e).card)) =
            pairAvg (fun p : Pairing n r => -(loopCoeff p e - (doublePairs p e).card)) by
          simp only [pairAvg, sum_neg_distrib, neg_div]]
        exact pairAvg_mono fun p => (neg_le_abs _).trans (loopMass_bounds p e).2
      · exact pairAvg_mono fun p => (le_abs_self _).trans (loopMass_bounds p e).2

end Virial.RandomMatching
