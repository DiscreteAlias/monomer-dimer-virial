import Virial.RandomOccupRows
import Virial.RandomLoop

/-!
# Loop weights on ordinary and exceptional unions
-/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching
namespace Occupancy

variable {n r e : ℕ}

theorem rowWt_support (s : Finset (Fin n × Fin r)) :
    rowWt s = ∏ i ∈ occupiedRows s, (1 - ((s.filter (fun a => a.1 = i)).card : ℝ)) := by
  unfold rowWt
  symm
  refine prod_subset (subset_univ _) ?_
  intro i _ hi
  have he : (s.filter (fun a => a.1 = i)).card = 0 := by
    exact not_ne_iff.mp (fun h => hi (mem_occupiedRows.mpr h))
  rw [he,Nat.cast_zero,sub_zero]

theorem rowWt_ineligible {s : Finset (Fin n × Fin r)} (hs : ¬ Eligible s) :
    rowWt s = 0 := by
  unfold Eligible at hs
  push_neg at hs
  obtain ⟨i,hi⟩ := hs
  unfold rowWt
  exact prod_eq_zero (mem_univ i) (by rw [hi,Nat.cast_one,sub_self])

theorem rowWt_double {s : Finset (Fin n × Fin r)} (hs : DoubleRows s) :
    rowWt s = (-1:ℝ)^(occupiedRows s).card := by
  rw [rowWt_support, ← prod_const]
  refine prod_congr rfl fun i hi => ?_
  rw [(hs i).resolve_left (mem_occupiedRows.mp hi)]
  norm_num

theorem rowWt_bound (s : Finset (Fin n × Fin r)) :
    |rowWt s| ≤ (1+(s.card : ℝ))^s.card := by
  rw [rowWt_support,abs_prod]
  calc
    _ ≤ ∏ _i ∈ occupiedRows s, (1+(s.card : ℝ)) := by
      refine prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
      have h : ((s.filter (fun a => a.1 = i)).card : ℝ) ≤ s.card :=
        Nat.cast_le.mpr (card_filter_le _ _)
      have h₀ : (0:ℝ) ≤ ((s.filter (fun a => a.1 = i)).card : ℝ) := by positivity
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ ≤ _ := by
      rw [prod_const]
      exact pow_le_pow_right₀ (by simp) (show (occupiedRows s).card ≤ s.card from card_image_le)

theorem weight_double {p : Pairing n r} {s : Finset (Fin n × Fin r)}
    (hs : s ∈ doublePairs p e) : rowWt s * rowWt (s.image p) = 1 := by
  obtain ⟨_,hd,hi⟩ := mem_doublePairs.mp hs
  have he := hi.card_eq
  rw [card_image_of_injective _ p.injective] at he
  have hc := hd.card_eq
  have he' : (occupiedRows (s.image p)).card = (occupiedRows s).card := by omega
  rw [rowWt_double hd,rowWt_double hi,he',← mul_pow]
  norm_num

def weightBound (e : ℕ) : ℝ := (1+(e:ℝ))^e * (1+(e:ℝ))^e

theorem weight_le {p : Pairing n r} {s : Finset (Fin n × Fin r)}
    (hs : s ∈ eligiblePairs p e) :
    |rowWt s * rowWt (s.image p)| ≤ weightBound e := by
  rw [abs_mul]
  have h := mul_le_mul (rowWt_bound s) (rowWt_bound (s.image p))
    (abs_nonneg _) (by positivity)
  rw [card_image_of_injective _ p.injective, (mem_eligiblePairs.mp hs).1] at h
  exact h

end Occupancy

open Occupancy
variable {n r : ℕ}

theorem loopCoeff_eligible (p : Pairing n r) (e : ℕ) :
    loopCoeff p e = ∑ s ∈ eligiblePairs p e, rowWt s * rowWt (s.image p) := by
  have hmap (s : Finset (Fin n × Fin r)) : s.map p.toEmbedding = s.image p := by
    ext a
    rw [mem_map,mem_image]
    rfl
  unfold loopCoeff
  simp only [hmap]
  symm
  apply sum_subset
  · intro s hs
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_eligiblePairs.mp hs).1⟩
  · intro s hs hn
    have he := (mem_powersetCard.mp hs).2
    by_cases h : Eligible s
    · have hi : ¬ Eligible (s.image p) := fun hi => hn (mem_eligiblePairs.mpr ⟨he,h,hi⟩)
      rw [rowWt_ineligible hi,mul_zero]
    · rw [rowWt_ineligible h,zero_mul]

theorem abs_loopCoeff_le (p : Pairing n r) (e : ℕ) :
    |loopCoeff p e| ≤ weightBound e * (eligiblePairs p e).card := by
  rw [loopCoeff_eligible]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _s ∈ eligiblePairs p e, weightBound e :=
      sum_le_sum fun _ hs => weight_le hs
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

theorem abs_loopCoeff_sub_le (p : Pairing n r) (e : ℕ) :
    |loopCoeff p e - (eligiblePairs p e).card| ≤
      (weightBound e + 1) * (exceptionalPairs p e).card := by
  have he : loopCoeff p e - (eligiblePairs p e).card =
      ∑ s ∈ exceptionalPairs p e, (rowWt s * rowWt (s.image p) - 1) := by
    calc
      _ = ∑ s ∈ eligiblePairs p e, (rowWt s * rowWt (s.image p) - 1) := by
        rw [sum_sub_distrib,← loopCoeff_eligible]
        simp
      _ = _ := by
        symm
        refine sum_subset (show exceptionalPairs p e ⊆ eligiblePairs p e from sdiff_subset) ?_
        intro s hs hn
        have hd : s ∈ doublePairs p e := by
          by_contra h
          exact hn (mem_sdiff.mpr ⟨hs,h⟩)
        rw [weight_double hd,sub_self]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _s ∈ exceptionalPairs p e, (weightBound e + 1) := by
      refine sum_le_sum fun s hs => ?_
      exact (abs_sub _ _).trans (add_le_add (weight_le (mem_sdiff.mp hs).1) abs_one.le)
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

end Virial.RandomMatching
