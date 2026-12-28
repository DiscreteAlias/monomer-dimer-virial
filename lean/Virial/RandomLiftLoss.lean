import Virial.RandomLiftClean

/-! Forcing a circuit preserves every circuit whose two stub sets
are disjoint from it. All losses can be charged to its occupied rows. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift
open Estimation Stein Forcing

variable {n r m k : ℕ} {P : Law (Pairing n r)} {A : ℝ}

def lengthOf (i : Fin m) := 2*(i.val+1)

theorem len_pos (i : Fin m) : 0 < lengthOf i := by unfold lengthOf; omega

theorem len_le (i : Fin m) : lengthOf i ≤ 2*m := by unfold lengthOf; omega

def loss (p : Pairing n r) (s : EdgeSet n r) (q : Pairing n r) (j : Fin m) :=
  ∑ x ∈ rows (s,s.image p), ((touches x (lengthOf j) q).card:ℝ)

theorem loss_bound (hA : 0 ≤ A) (hb : ImageBound P A (2*m)) (hk : 2*m ≤ n)
    {p : Pairing n r} {s : EdgeSet n r} {i : Fin m} (hs : s ∈ circuits p (lengthOf i))
    (j : Fin m) : expectation P (fun q => loss p s q j) ≤
      (2*(m:ℝ)) * (base r A ^ (2*m) / n) := by
  obtain ⟨hc,hl,hr⟩ := mem_eligiblePairs.mp (circuits_sub _ _ hs)
  have ht := (card_image_of_injective s p.injective).trans hc
  have hh : (rows (s,s.image p)).card ≤ 2*m := by
    refine (card_union_le _ _).trans ?_
    change (occupiedRows s).card + (occupiedRows (s.image p)).card ≤ 2*m
    have h₁ := row_bound hl
    have h₂ := row_bound hr
    have h₃ := len_le i
    omega
  simp only [expectation,loss,mul_sum]
  rw [sum_comm]
  refine (sum_le_sum (fun x _ => touches_bound x hA hb (len_pos j) (len_le j) hk)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hbase := one_base r hA
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity)

def hits (p : Pairing n r) (s : EdgeSet n r) (q : Pairing n r) (j : Fin m) :=
  (circuits q (lengthOf j)).filter fun t => ¬ Disjoint (rows (s,s.image p)) (rows (t,t.image q))

theorem hits_le (p : Pairing n r) (s : EdgeSet n r) (q : Pairing n r) (j : Fin m) :
    ((hits p s q j).card:ℝ) ≤ loss p s q j := by
  have h : hits p s q j ⊆
      (rows (s,s.image p)).biUnion fun x => touches x (lengthOf j) q := by
    intro t ht
    obtain ⟨hc,hh⟩ := mem_filter.mp ht
    obtain ⟨x,hx,ht⟩ := not_disjoint_iff.mp hh
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hc,ht⟩⟩
  unfold loss
  exact_mod_cast (card_le_card h).trans card_biUnion_le


theorem survive {p : Pairing n r} {s : EdgeSet n r} {i : Fin m}
    (hs : s ∈ circuits p (lengthOf i)) (q : Pairing n r) (j : Fin m) :
    (counts q m j:ℝ) - loss p s q j ≤
      (death (counts (force (word p s) q) m) i j:ℝ) := by
  let D := (circuits q (lengthOf j)).filter fun t => Disjoint (rows (s,s.image p)) (rows (t,t.image q))
  let E := circuits (force (word p s) q) (lengthOf j)
  have hsub : D ⊆ E.erase s := by
    intro t ht
    obtain ⟨hc,hd⟩ := mem_filter.mp ht
    have ha : Disjoint s t := by
      refine disjoint_left.mpr fun x hx hy => disjoint_left.mp hd
        (mem_union_left _ (show x.1 ∈ occupiedRows s from mem_image.mpr ⟨x,hx,rfl⟩))
        (mem_union_left _ (show x.1 ∈ occupiedRows t from mem_image.mpr ⟨x,hy,rfl⟩))
    have hb : Disjoint (s.image p) (t.image q) := by
      refine disjoint_left.mpr fun x hx hy => disjoint_left.mp hd
        (mem_union_right _ (show x.1 ∈ occupiedRows (s.image p) from mem_image.mpr ⟨x,hx,rfl⟩))
        (mem_union_right _ (show x.1 ∈ occupiedRows (t.image q) from mem_image.mpr ⟨x,hy,rfl⟩))
    refine mem_erase.mpr ⟨?_,forced_survives hc ha hb⟩
    intro h
    obtain ⟨x,hx⟩ := (mem_circuits.mp hs).2.2.1
    exact disjoint_left.mp ha hx (by rw [h]; exact hx)
  have he : (D.card:ℝ) + (hits p s q j).card = counts q m j := by
    exact_mod_cast (show D.card + (hits p s q j).card = counts q m j from
      card_filter_add_card_filter_not _ _)
  refine le_trans (b := (D.card:ℝ)) (by linarith [hits_le p s q j]) ?_
  apply Nat.cast_le.mpr
  by_cases h : j = i
  · subst j
    have hc := card_le_card hsub
    rw [card_erase_of_mem (show s ∈ E from forced_circuit hs q)] at hc
    simpa only [death,putAt,if_true,counts,E,lengthOf] using hc
  · have hc := card_le_card (hsub.trans (erase_subset _ _))
    simpa only [death,putAt,if_neg h,counts,E,lengthOf] using hc


def amount (x : Fin m → ℕ) := ∑ j, (x j:ℝ)

theorem mismatch (x y : Fin m → ℕ) (l : Fin m → ℝ) (hl : ∀ j, 0 ≤ l j)
    (hy : ∀ j, (x j:ℝ) - l j ≤ (y j:ℝ)) :
    (if x = y then (0:ℝ) else 1) ≤ amount y - amount x + 2 * ∑ j, l j := by
  have hu (j) : |(y j:ℝ) - x j| ≤ (y j:ℝ) - x j + 2*l j := by
    rw [abs_le]
    constructor <;> linarith [hl j,hy j]
  have ht := sum_le_sum (s := univ) (fun j _ => hu j)
  rw [sum_add_distrib, sum_sub_distrib,← mul_sum] at ht
  refine le_trans ?_ ht
  split
  · exact sum_nonneg fun _ _ => abs_nonneg _
  · next h =>
      obtain ⟨j,hj⟩ := Function.ne_iff.mp h
      refine le_trans ?_ (single_le_sum (f := fun j => |(y j:ℝ) - x j|)
        (fun _ _ => abs_nonneg _) (mem_univ j))
      rcases lt_or_gt_of_ne hj with h' | h'
      · exact le_trans (by linarith [show (x j:ℝ)+1 ≤ y j by exact_mod_cast h']) (le_abs_self _)
      · exact le_trans (by linarith [show (y j:ℝ)+1 ≤ x j by exact_mod_cast h']) (neg_le_abs _)

theorem remove (x : Fin m → ℕ) (i : Fin m) (hi : 0 < x i) :
    amount (death x i) = amount x - 1 := by
  have he (j : Fin m) : (death x i j:ℝ) = (x j:ℝ) - if j = i then 1 else 0 := by
    by_cases h : j = i
    · subst j
      simp [death,putAt,Nat.cast_sub (show 1 ≤ x i from hi)]
    · simp [death,putAt,h]
  simp [amount,he,sum_sub_distrib]

end Virial.RandomMatching.Inverse.Lift
