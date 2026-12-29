import Virial.RandomSingleExperiment

/-!
# A first-moment bound for the unobserved coefficients

Pad the union of the occupied row labels of two eligible supports to
size j. This avoids counting isomorphism classes of patterns and keeps
an exponential bound even for growing j.
-/
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse
open Estimation Occupancy

variable {n r j k : ℕ} {A S : ℝ}

theorem row_exp (s : Finset (Fin n × Fin r)) : |rowWt s| ≤ 2 ^ s.card := by
  rw [rowWt_support, abs_prod, ← sum_occupiedRows s, ← prod_pow_eq_pow_sum]
  refine prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
  let t := (s.filter (fun a => a.1 = i)).card
  have he : (t:ℝ) + 1 ≤ 2^t := by
    exact_mod_cast (show t+1 ≤ 2^t by apply Nat.lt_two_pow_self)
  change |1 - (t:ℝ)| ≤ 2^t
  exact abs_le.mpr ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) t]⟩

theorem support_pairs (r : ℕ) (hj : j ≤ n) :
    ((eligibleSets n r j) ×ˢ (eligibleSets n r j)).card ≤
      n.choose j * (2^r * 2^r)^j := by
  let F := (univ : Finset (Fin n)).powersetCard j
  let E := fun t : Finset (Fin n) => (t ×ˢ (univ : Finset (Fin r))).powerset
  have hrow (s : Finset (Fin n × Fin r)) (hs : s ∈ eligibleSets n r j) :
      2 * (occupiedRows s).card ≤ j := by
    obtain ⟨he,ha⟩ := mem_eligibleSets.mp hs
    rw [← he]
    by_cases hd : DoubleRows s
    · exact hd.card_eq.ge
    · exact (ha.card_lt hd).le
  have hu (s : Finset (Fin n × Fin r)) (t : Finset (Fin n)) (hs : occupiedRows s ⊆ t) :
      s ∈ E t := by
    apply mem_powerset.mpr
    intro a ha
    exact mem_product.mpr ⟨hs (mem_image.mpr ⟨a,ha,rfl⟩),mem_univ _⟩
  have hsub : (eligibleSets n r j) ×ˢ (eligibleSets n r j) ⊆
      F.biUnion (fun t => E t ×ˢ E t) := by
    rintro ⟨u,v⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    have hcard : (occupiedRows u ∪ occupiedRows v).card ≤ j :=
      (card_union_le _ _).trans (by have hu₀ := hrow u ha; have hv₀ := hrow v hb; omega)
    obtain ⟨t,ht,ht',he⟩ := exists_subsuperset_card_eq (subset_univ _) hcard
      (show j ≤ (univ : Finset (Fin n)).card by simpa using hj)
    refine mem_biUnion.mpr ⟨t,mem_powersetCard.mpr ⟨ht',he⟩,mem_product.mpr ⟨?_,?_⟩⟩
    · exact hu _ _ (Subset.trans subset_union_left ht)
    · exact hu _ _ (Subset.trans subset_union_right ht)
  refine ((card_le_card hsub).trans card_biUnion_le).trans_eq ?_
  have eq (t) (ht : t ∈ F) : (E t ×ˢ E t).card = (2^r * 2^r)^j := by
    have hc := (mem_powersetCard.mp ht).2
    simp only [E, card_product, card_powerset, card_univ, Fintype.card_fin, hc,
      mul_pow, ← pow_mul, mul_comm j r]
  rw [sum_congr rfl eq]
  simp [F,card_powersetCard]


theorem coefficient_bound (p : Pairing n r) (j : ℕ) :
    |loopCoeff p j| ≤ 4^j * ((eligiblePairs p j).card:ℝ) := by
  rw [loopCoeff_eligible]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _s ∈ eligiblePairs p j, (4:ℝ)^j := by
      refine sum_le_sum fun s hs => ?_
      rw [abs_mul]
      refine (mul_le_mul (row_exp s) (row_exp (s.image p)) (abs_nonneg _) (by positivity)).trans_eq ?_
      rw [card_image_of_injective _ p.injective, (mem_eligiblePairs.mp hs).1, ← mul_pow]
      norm_num
    _ = _ := by simp [mul_comm]

abbrev SupportPair (n r : ℕ) := Finset (Fin n × Fin r) × Finset (Fin n × Fin r)

def imageEvent (t : SupportPair n r) : Set (Pairing n r) := {p | t.1.image p = t.2}

theorem eligible_card_sum (p : Pairing n r) (j : ℕ) :
    ((eligiblePairs p j).card:ℝ) = ∑ t ∈ eligibleSets n r j ×ˢ eligibleSets n r j,
      if p ∈ imageEvent t then (1:ℝ) else 0 := by
  rw [sum_product, eligiblePairs, ← sum_boole]
  refine sum_congr rfl fun s hs => ?_
  have ht := (mem_eligibleSets.mp hs).1
  simp only [imageEvent, Set.mem_setOf_eq]
  have he : s.image p ∈ eligibleSets n r j ↔ Eligible (s.image p) := by
    rw [mem_eligibleSets, card_image_of_injective _ p.injective, ht, and_iff_right rfl]
  by_cases h : Eligible (s.image p)
  · rw [if_pos h, sum_eq_single (s.image p)]
    · rw [if_pos rfl]
    · intro t _ hne
      exact if_neg (Ne.symm hne)
    · exact fun hx => (hx (he.mpr h)).elim
  · rw [if_neg h]
    symm
    refine sum_eq_zero fun t ht' => if_neg ?_
    intro hh
    exact h (he.mp (hh.symm ▸ ht'))

def Sparse (P : Law (Pairing n r)) (A : ℝ) (k : ℕ) : Prop :=
  ∀ j ≤ k, ∀ t ∈ eligibleSets n r j ×ˢ eligibleSets n r j,
    (n.choose j : ℝ) * eventMass P (imageEvent t) ≤ A^j

def growth (r : ℕ) (A : ℝ) : ℝ := 4 * ((2^r * 2^r) * A)

theorem sparse_moment {P : Law (Pairing n r)} (hA : 0 ≤ A) (hk : k ≤ n)
    (hs : Sparse P A k) (hj : j ≤ k) :
    ∑ p, P.mass p * |loopCoeff p j| ≤ growth r A ^ j := by
  let E := eligibleSets n r j ×ˢ eligibleSets n r j
  have hm : (∑ p, P.mass p * ((eligiblePairs p j).card:ℝ)) =
      ∑ t ∈ E, eventMass P (imageEvent t) := by
    simp only [eligible_card_sum, mul_sum, eventMass, tsum_fintype]
    rw [sum_comm]
    refine sum_congr rfl fun t ht => sum_congr rfl fun p _ => ?_
    by_cases h : p ∈ imageEvent t
    · rw [if_pos h, mul_one, Set.indicator_of_mem h]
    · rw [if_neg h, mul_zero, Set.indicator_of_notMem h]
  have hn : (0:ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos (hj.trans hk)
  have he : (E.card : ℝ) ≤ (n.choose j : ℝ) * ((2:ℝ)^r * 2^r)^j := by
    exact_mod_cast support_pairs r (hj.trans hk)
  calc
    _ ≤ ∑ p, (4:ℝ)^j * (P.mass p * ((eligiblePairs p j).card:ℝ)) := by
      refine sum_le_sum fun p _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (coefficient_bound p j) (P.nonneg p)
    _ = 4^j * ∑ t ∈ E, eventMass P (imageEvent t) := by rw [← mul_sum, hm]
    _ ≤ growth r A ^ j := by
      rw [growth, mul_pow, mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_of_mul_le_mul_left _ hn
      rw [mul_sum]
      refine (sum_le_sum (fun t ht => hs j hj t ht)).trans ?_
      rw [sum_const, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right he (by positivity)


theorem sparse_sum {P : Law (Pairing n r)} (hA : 0 ≤ A) (hk : k ≤ n)
    (hs : Sparse P A k) (hS : 1 ≤ S) (hg : growth r A ≤ S/2) :
    ∑ p, P.mass p * Inverse.mass (loopCoeff p) k S ≤ 2 := by
  have hp : 0 < S := by linarith
  simp only [Inverse.mass, mul_sum, ← mul_div_assoc]
  rw [sum_comm]
  have hsum : ∑ j ∈ range (k+1), (1/2:ℝ)^j ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
    rw [show (1/2 : ℝ) - 1 = -(1/2) by norm_num, div_neg, div_div_eq_mul_div, div_one]
    linarith [show 0 < (1/2:ℝ)^(k+1) by positivity]
  refine le_trans (sum_le_sum ?_) hsum
  intro j hj
  rw [← sum_div]
  refine (div_le_div_of_nonneg_right (sparse_moment hA hk hs (mem_range_succ_iff.mp hj))
    (by positivity : 0 ≤ S^j)).trans ?_
  rw [← div_pow]
  exact pow_le_pow_left₀ (by unfold growth; positivity) ((div_le_iff₀ hp).mpr (by linarith)) _

theorem sparse_tight {l : Filter ℕ} {P : (n : ℕ) → Law (Pairing n r)} {k : ℕ → ℕ}
    (hA : 0 ≤ A) (hk : ∀ᶠ n in l, k n ≤ n) (hs : ∀ᶠ n in l, Sparse (P n) A (k n))
    (hS : 1 ≤ S) (hg : growth r A ≤ S/2) :
    TightMass P k S l := by
  intro ε hε
  have hC : 0 < 3/ε := by positivity
  refine ⟨3/ε,hC,?_⟩
  filter_upwards [hk,hs] with n hn hv
  apply lt_of_mul_lt_mul_left _ hC.le
  rw [div_mul_cancel₀ _ hε.ne']
  refine lt_of_le_of_lt ?_ (by norm_num : (2:ℝ) < 3)
  refine le_trans ?_ (sparse_sum hA hn hv hS hg)
  rw [eventMass, tsum_fintype, mul_sum]
  apply sum_le_sum
  intro p _
  by_cases h : 3/ε < Inverse.mass (loopCoeff p) (k n) S
  · rw [Set.indicator_of_mem (show p ∈ {u | 3/ε < Inverse.mass (loopCoeff u) (k n) S} from h), mul_comm]
    exact mul_le_mul_of_nonneg_left h.le ((P n).nonneg p)
  · rw [Set.indicator_of_notMem (show p ∉ {u | 3/ε < Inverse.mass (loopCoeff u) (k n) S} from h),
        mul_zero]
    have hp : 0 < S := by linarith
    exact mul_nonneg ((P n).nonneg p) (sum_nonneg fun _ _ => by positivity)

end Virial.RandomMatching.Inverse
