import Virial.RandomLiftForce
import Virial.RandomClean

/-! Rooted and exceptional supports in typed pairings. Erasing one fixed
row gives the same estimate for both families. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift
open Estimation Occupancy

variable {n r j k : ℕ} {P : Law (Pairing n r)} {A : ℝ}

def rows (t : SupportPair n r) := occupiedRows t.1 ∪ occupiedRows t.2

def rare (r : ℕ) (x : Fin n) (j : ℕ) : Finset (SupportPair n r) :=
  univ.filter fun t => t.1.card = j+1 ∧ t.2.card = j+1 ∧ ((rows t).erase x).card ≤ j

theorem rare_card (r : ℕ) (x : Fin n) (hj : j ≤ n) :
    (rare r x j).card ≤ n.choose j * (2^r * 2^r)^(j+1) := by
  let F := (univ : Finset (Fin n)).powersetCard j
  let E := fun t : Finset (Fin n) => (insert x t ×ˢ (univ : Finset (Fin r))).powerset
  have hu (s : Finset (Fin n × Fin r)) (t : Finset (Fin n)) (hs : occupiedRows s ⊆ insert x t) :
      s ∈ E t := by
    apply mem_powerset.mpr
    intro a ha
    exact mem_product.mpr ⟨hs (mem_image.mpr ⟨a,ha,rfl⟩),mem_univ _⟩
  have hsub : rare r x j ⊆ F.biUnion (fun t => E t ×ˢ E t) := by
    intro z hz
    have hcard := (mem_filter.mp hz).2.2.2
    obtain ⟨t,ht,ht',he⟩ := exists_subsuperset_card_eq (subset_univ _) hcard
      (show j ≤ (univ : Finset (Fin n)).card by simpa using hj)
    have hh : rows z ⊆ insert x t := by
      intro a ha
      by_cases h : a = x
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert_of_mem (ht (mem_erase.mpr ⟨h,ha⟩))
    refine mem_biUnion.mpr ⟨t,mem_powersetCard.mpr ⟨ht',he⟩,mem_product.mpr ⟨?_,?_⟩⟩
    · exact hu _ _ (Subset.trans subset_union_left hh)
    · exact hu _ _ (Subset.trans subset_union_right hh)
  refine ((card_le_card hsub).trans card_biUnion_le).trans ?_
  have eq (t) (ht : t ∈ F) : (E t ×ˢ E t).card ≤ (2^r * 2^r)^(j+1) := by
    have hc := (mem_powersetCard.mp ht).2
    rw [card_product, mul_pow]
    have h : (E t).card ≤ (2^r)^(j+1) := by
      simp only [E,card_powerset,card_product,card_univ,Fintype.card_fin,← pow_mul]
      rw [Nat.mul_comm _ r]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ((card_insert_le _ _).trans (by omega)))
    exact Nat.mul_le_mul h h
  refine (sum_le_sum eq).trans_eq ?_
  simp [F,card_powersetCard]


def base (r : ℕ) (A : ℝ) : ℝ := 1 + 2 * ((2^r * 2^r) * A)
theorem one_base (r : ℕ) (hA : 0 ≤ A) : 1 ≤ base r A := by
  unfold base
  exact le_add_of_nonneg_right (by positivity)

theorem rare_cost (x : Fin n) (hA : 0 ≤ A) (hb : ImageBound P A k)
    (hj : j+1 ≤ k) (hk : k ≤ n) :
    ∑ t ∈ rare r x j, eventMass P (imageEvent t) ≤ base r A ^ (j+1) / n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let C : ℝ := 2^r * 2^r
  have hc : ((rare r x j).card:ℝ) ≤ (n.choose j : ℝ) * C^(j+1) := by
    unfold C
    exact_mod_cast rare_card r x (show j ≤ n by omega)
  have hd : (n.choose j:ℝ) * j.factorial ≤ (n:ℝ)^j := by
    exact_mod_cast (show n.choose j * j.factorial ≤ n^j by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n j)
  have hC : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ ∑ _t ∈ rare r x j, ((j+1).factorial : ℝ) * (A/n)^(j+1) := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨h₁,h₂,_⟩ := (mem_filter.mp ht).2
      simpa only [h₁] using hb t.1 t.2 (h₁.trans h₂.symm) (h₁.trans_le hj)
    _ ≤ ((n.choose j : ℝ) * C^(j+1)) * (((j+1).factorial : ℝ) * (A/n)^(j+1)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (n.choose j * (j.factorial:ℝ)) * ((j+1:ℝ) * C^(j+1) * (A/n)^(j+1)) := by
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]; ring
    _ ≤ (n:ℝ)^j * ((j+1:ℝ) * C^(j+1) * (A/n)^(j+1)) :=
      mul_le_mul_of_nonneg_right hd (by positivity)
    _ = ((j+1:ℝ) * (C*A)^(j+1)) / n := by
      rw [div_pow,pow_succ (n:ℝ),mul_pow C A]
      field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hn.le
      have hh : (j:ℝ)+1 ≤ 2^(j+1) := by exact_mod_cast (show j+1 < 2^(j+1) from Nat.lt_two_pow_self).le
      refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (C*A)^(j+1))).trans ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) _

theorem rare_expect (x : Fin n) (hA : 0 ≤ A) (hb : ImageBound P A k)
    (hj : j+1 ≤ k) (hk : k ≤ n) (S : Pairing n r → Finset (EdgeSet n r))
    (hS : ∀ p s, s ∈ S p → (s,s.image p) ∈ rare r x j) :
    expectation P (fun p => ((S p).card:ℝ)) ≤ base r A ^ (j+1) / n := by
  refine le_trans ?_ (rare_cost x hA hb hj hk)
  simp only [eventMass,tsum_fintype,expectation]
  rw [sum_comm (s := rare r x j)]
  refine sum_le_sum fun p _ => ?_
  simp only [Set.indicator, ← sum_filter,sum_const,nsmul_eq_mul]
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (P.nonneg p)
  refine card_le_card_of_injOn (fun s => (s,s.image p)) ?_ ?_
  · exact fun s hs => mem_filter.mpr ⟨hS p s hs,rfl⟩
  · exact fun _ _ _ _ h => congrArg Prod.fst h

theorem row_bound {s : EdgeSet n r} (hs : Eligible s) : 2*(occupiedRows s).card ≤ s.card := by
  by_cases hd : DoubleRows s
  · exact hd.card_eq.ge
  · exact (hs.card_lt hd).le

theorem exceptional_rare (x : Fin n) (p : Pairing n r) (s : EdgeSet n r)
    (hs : s ∈ exceptionalPairs p (j+1)) : (s,s.image p) ∈ rare r x j := by
  obtain ⟨he,hd⟩ := mem_sdiff.mp hs
  obtain ⟨hc,hl,hr⟩ := mem_eligiblePairs.mp he
  have ht := (card_image_of_injective s p.injective).trans hc
  refine mem_filter.mpr ⟨mem_univ _, hc, ht, ?_⟩
  refine (card_le_card (erase_subset _ _)).trans ((card_union_le _ _).trans ?_)
  have h₁ := row_bound hl
  have h₂ := row_bound hr
  by_cases hh : DoubleRows s
  · have hlt := hr.card_lt (fun hh' => hd (mem_doublePairs.mpr ⟨hc,hh,hh'⟩))
    change (occupiedRows s).card + (occupiedRows (s.image p)).card ≤ j
    omega
  · have hlt := hl.card_lt hh
    change (occupiedRows s).card + (occupiedRows (s.image p)).card ≤ j
    omega


end Virial.RandomMatching.Inverse.Lift
