import Virial.RandomOccupWeight

/-!
# One-sided loop weights by the number of occupied rows

Select a pair in each occupied row of an eligible set. The remaining
stubs form a subset of known size in these same rows. Counting all such
descriptions is an upper bound even when a set has several descriptions.
Each additional stub costs at most a factor two in absolute row weight.
-/

noncomputable section
open Finset
open scoped Classical

namespace Virial.RandomMatching.Excess
open Occupancy

variable {n r e j : ℕ}

def layer (n r e j : ℕ) : Finset (Finset (Fin n × Fin r)) :=
  (eligibleSets n r e).filter (fun s => (occupiedRows s).card = j)

theorem mem_layer {s : Finset (Fin n × Fin r)} :
    s ∈ layer n r e j ↔ s.card = e ∧ Eligible s ∧ (occupiedRows s).card = j := by
  rw [layer, mem_filter, mem_eligibleSets, and_assoc]

/-- Select two stubs in each occupied row. -/
theorem exists_double_subset (s : Finset (Fin n × Fin r)) (hs : Eligible s) :
    ∃ b ⊆ s, DoubleRows b ∧ occupiedRows b = occupiedRows s := by
  let t := occupiedRows s
  have hpair (i : ↥t) : ∃ a : LabelPair r, a.val ⊆ labels s i.val := by
    have htwo : 2 ≤ (labels s i.val).card := by
      rw [card_labels]
      have h0 := mem_occupiedRows.mp (show i.val ∈ occupiedRows s from i.property)
      have h1 := hs i.val
      omega
    have hpos : 0 < ((labels s i.val).powersetCard 2).card := by
      rw [card_powersetCard]
      exact Nat.choose_pos htwo
    obtain ⟨a, ha⟩ := card_pos.mp hpos
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp ha
    exact ⟨⟨a, mem_powersetCard.mpr ⟨subset_univ _, hcard⟩⟩, hsub⟩
  let f : ↥t → LabelPair r := fun i => (hpair i).choose
  have hf (i : ↥t) : (f i).val ⊆ labels s i.val := (hpair i).choose_spec
  refine ⟨ofLabels t f, ?_, ?_, ?_⟩
  · intro x hx
    rw [ofLabels, mem_filter] at hx
    obtain ⟨_, hi, hj⟩ := hx
    exact mem_labels.mp (hf ⟨x.1,hi⟩ hj)
  · intro i
    rw [card_ofLabels]
    split <;> simp
  · change occupiedRows (ofLabels t f) = t
    ext i
    rw [mem_occupiedRows, card_ofLabels]
    by_cases hi : i ∈ t <;> simp [hi]

/-- Keep the binomial coefficient for the additional stubs. -/
theorem fiber_card (r e : ℕ) (t : Finset (Fin n)) :
    ((eligibleSets n r e).filter (fun s => occupiedRows s = t)).card ≤
      (r.choose 2)^t.card * (t.card*r).choose (e-2*t.card) := by
  let B := (univ : Finset (Finset (Fin n × Fin r))).filter
    (fun b => DoubleRows b ∧ occupiedRows b = t)
  let A := (t ×ˢ (univ : Finset (Fin r))).powersetCard (e-2*t.card)
  have hcover : (eligibleSets n r e).filter (fun s => occupiedRows s = t) ⊆
      (B ×ˢ A).image (fun u => u.1 ∪ u.2) := by
    intro s hs
    obtain ⟨hs, ht⟩ := mem_filter.mp hs
    obtain ⟨he, hg⟩ := mem_eligibleSets.mp hs
    obtain ⟨b, hb, hdouble, hrows⟩ := exists_double_subset s hg
    have hbc : b.card = 2*t.card := by rw [hdouble.card_eq, hrows, ht]
    have hB : b ∈ B := mem_filter.mpr ⟨mem_univ _, hdouble, hrows.trans ht⟩
    have hA : s \ b ∈ A := by
      refine mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro x hx
        refine mem_product.mpr ⟨?_, mem_univ _⟩
        rw [← ht]
        exact mem_image.mpr ⟨x, (mem_sdiff.mp hx).1, rfl⟩
      · rw [card_sdiff_of_subset hb, he, hbc]
    refine mem_image.mpr ⟨(b, s \ b), mem_product.mpr ⟨hB,hA⟩, ?_⟩
    change b ∪ (s \ b) = s
    ext x
    rw [mem_union, mem_sdiff]
    constructor
    · exact fun h => h.elim (fun hxb => hb hxb) (fun hx => hx.1)
    · intro hx
      by_cases hxb : x ∈ b
      · exact Or.inl hxb
      · exact Or.inr ⟨hx, hxb⟩
  refine ((card_le_card hcover).trans card_image_le).trans_eq ?_
  rw [card_product]
  unfold B A
  rw [card_double_fiber, card_powersetCard, card_product, card_univ, Fintype.card_fin]

theorem layer_card_choose (n r e j : ℕ) :
    (layer n r e j).card ≤ n.choose j * (r.choose 2)^j * (j*r).choose (e-2*j) := by
  let T := (univ : Finset (Fin n)).powersetCard j
  have he : layer n r e j =
      (eligibleSets n r e).filter (fun s => occupiedRows s ∈ T) := by
    ext s
    simp [layer, T]
  rw [he, ← sum_card_fiberwise_eq_card_filter]
  calc
    _ ≤ ∑ _t ∈ T, (r.choose 2)^j * (j*r).choose (e-2*j) := by
      refine sum_le_sum fun t ht => ?_
      have ht' : t.card = j := (mem_powersetCard.mp ht).2
      exact (fiber_card r e t).trans_eq (by rw [ht'])
    _ = _ := by simp [T, card_powersetCard, mul_assoc]

private theorem choose_le_power (u b : ℕ) : u.choose b ≤ u^b := by
  refine le_trans ?_ (Nat.descFactorial_le_pow u b)
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)

theorem layer_card (n r e j : ℕ) :
    (layer n r e j).card ≤ n.choose j * (r.choose 2)^j * (j*r)^(e-2*j) :=
  (layer_card_choose n r e j).trans (Nat.mul_le_mul_left _ (choose_le_power _ _))

private theorem weight_factor (k : ℕ) (hk : 2 ≤ k) :
    |1 - (k : ℝ)| ≤ (2 : ℝ)^(k-2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  have h : 1 + (d : ℝ) ≤ (2 : ℝ)^d := by
    induction d with
    | zero => norm_num
    | succ d ih =>
      rw [Nat.cast_succ, pow_succ]
      have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
      linarith
  have htwo : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [Nat.add_sub_cancel_left, Nat.cast_add, htwo]
  have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem extra_power_product (t : Finset (Fin n)) (d : Fin n → ℕ) :
    (∏ i ∈ t, (2 : ℝ)^(d i)) = 2^(∑ i ∈ t, d i) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => rw [prod_insert hi, sum_insert hi, ih, pow_add]

/-- Only the stubs beyond the first pair in each row affect this bound. -/
theorem abs_rowWt {s : Finset (Fin n × Fin r)} (hs : Eligible s) :
    |rowWt s| ≤ (2 : ℝ)^(s.card - 2*(occupiedRows s).card) := by
  let d (i : Fin n) := (s.filter (fun a => a.1 = i)).card
  have htwo (i : Fin n) (hi : i ∈ occupiedRows s) : 2 ≤ d i := by
    have h0 := mem_occupiedRows.mp hi
    have h1 := hs i
    unfold d
    omega
  have hsum : (∑ i ∈ occupiedRows s, (d i - 2)) + 2*(occupiedRows s).card = s.card := by
    calc
      _ = (∑ i ∈ occupiedRows s, (d i - 2)) + ∑ _i ∈ occupiedRows s, 2 := by
        simp [Nat.mul_comm]
      _ = ∑ i ∈ occupiedRows s, d i := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i hi => Nat.sub_add_cancel (htwo i hi)
      _ = _ := sum_occupiedRows s
  have he : (∑ i ∈ occupiedRows s, (d i - 2)) = s.card - 2*(occupiedRows s).card := by
    omega
  rw [rowWt_support, abs_prod]
  calc
    _ ≤ ∏ i ∈ occupiedRows s, (2 : ℝ)^(d i - 2) :=
      prod_le_prod (fun _ _ => abs_nonneg _) (fun i hi => weight_factor (d i) (htwo i hi))
    _ = _ := by rw [extra_power_product _ (fun i => d i - 2), he]

theorem layer_mass_choose (n r e j : ℕ) :
    (∑ s ∈ layer n r e j, |rowWt s|) ≤
      (n.choose j : ℝ) * (r.choose 2 : ℝ)^j * ((j*r).choose (e-2*j) : ℝ) * 2^(e-2*j) := by
  calc
    _ ≤ ∑ _s ∈ layer n r e j, (2 : ℝ)^(e-2*j) := by
      refine sum_le_sum fun s hs => ?_
      obtain ⟨hc, hg, hj⟩ := mem_layer.mp hs
      have h := abs_rowWt hg
      rw [hc, hj] at h
      exact h
    _ = ((layer n r e j).card : ℝ) * 2^(e-2*j) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast layer_card_choose n r e j)
      (by positivity)

theorem layer_mass (n r e j : ℕ) :
    (∑ s ∈ layer n r e j, |rowWt s|) ≤
      (n.choose j : ℝ) * (r.choose 2 : ℝ)^j * (2 * (e : ℝ) * r)^(e-2*j) := by
  have hc : (j*r).choose (e-2*j) ≤ (e*r)^(e-2*j) := by
    refine (choose_le_power _ _).trans ?_
    by_cases h : j ≤ e
    · exact pow_le_pow_left₀ (Nat.zero_le _) (Nat.mul_le_mul_right r h) _
    · simp [show e-2*j = 0 by omega]
  have hc' : ((j*r).choose (e-2*j) : ℝ) ≤ ((e : ℝ)*r)^(e-2*j) := by
    exact_mod_cast hc
  refine (layer_mass_choose n r e j).trans ?_
  rw [mul_assoc ((n.choose j : ℝ) * (r.choose 2 : ℝ)^j)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ ≤ ((e : ℝ)*r)^(e-2*j) * (2 : ℝ)^(e-2*j) :=
      mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = _ := by rw [← mul_pow, mul_comm ((e : ℝ)*r) 2, ← mul_assoc]

end Virial.RandomMatching.Excess
