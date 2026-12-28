import Virial.RandomApart
import Virial.RandomHit

/-!
# Finite comparison for disjoint counts

For two local selections of sizes a and b, the mean number of disjoint
pairs differs from the product of the means only by losses for input
and output collisions. Each loss is bounded on the full eligible family.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching

variable {n r a b : ℕ} {F G : Selection n r}

def selMean (F : Selection n r) : ℝ := pairAvg (fun p => ((F p).card : ℝ))
def occMean (n r b : ℕ) : ℝ := pairAvg (fun p : Pairing n r => ((eligiblePairs p b).card : ℝ))
def loss (n r a b : ℕ) : ℝ := (a:ℝ)*b / ((n:ℝ)*r)

theorem selMean_nonneg (F : Selection n r) : 0 ≤ selMean F :=
  pairAvg_nonneg fun _ => Nat.cast_nonneg _

theorem selMean_le (hg : ∀ p, G p ⊆ eligiblePairs p b) :
    selMean G ≤ occMean n r b :=
  pairAvg_mono fun p => Nat.cast_le.mpr (card_le_card (hg p))

private theorem avoid_two (hn : 0 < n) (hr : 0 < r) (s : EdgeSet n r)
    (p : Pairing n r) (hg : ∀ q, G q ⊆ eligiblePairs q b) :
    selMean G - 2 * (loss n r s.card b * occMean n r b) ≤
    pairAvg (fun q => ∑ t ∈ G q, mark (Disjoint s t) *
      mark (Disjoint (s.image p) (t.image q))) := by
  let I (t : EdgeSet n r) := mark (¬ Disjoint s t)
  let O (q : Pairing n r) (t : EdgeSet n r) := mark (¬ Disjoint (s.image p) (t.image q))
  let u q := ∑ t ∈ eligiblePairs q b, I t
  let v q := ∑ t ∈ eligiblePairs q b, O q t
  have hl : pairAvg u ≤ loss n r s.card b * occMean n r b := hit_left hn hr s b
  have hu : pairAvg v ≤ loss n r s.card b * occMean n r b := by
    have h := hit_right hn hr (s.image p) b
    rw [card_image_of_injective _ p.injective] at h
    exact h
  calc
    _ ≤ selMean G - (pairAvg u + pairAvg v) := by linarith
    _ ≤ _ := by
      unfold selMean
      rw [← pairAvg_add, ← pairAvg_sub]
      refine pairAvg_mono fun q => ?_
      apply sub_le_iff_le_add.mpr
      have h1 := sum_le_sum_of_subset_of_nonneg (hg q)
        (f := I) (fun _ _ _ => mark_nonneg _)
      have h2 := sum_le_sum_of_subset_of_nonneg (hg q)
        (f := O q) (fun _ _ _ => mark_nonneg _)
      refine le_trans ?_ (add_le_add le_rfl (add_le_add h1 h2))
      rw [← sum_add_distrib, ← sum_add_distrib]
      simpa only [sum_const, nsmul_eq_mul, mul_one] using
        (sum_le_sum (s := G q) (f := fun _ => (1:ℝ))
          (g := fun t => mark (Disjoint s t) * mark (Disjoint (s.image p) (t.image q)) +
            (I t + O q t)) fun t _ => by
          unfold I O
          by_cases h : Disjoint s t <;> by_cases h' : Disjoint (s.image p) (t.image q) <;>
            simp [h,h'])

theorem separated_lower (hn : 0 < n) (hr : 0 < r)
    (hf : ∀ p, F p ⊆ eligiblePairs p a) (hg : ∀ p, G p ⊆ eligiblePairs p b) :
    (selMean G - 2 * (loss n r a b * occMean n r b)) * selMean F ≤
    pairAvg (fun p => pairAvg (fun q => separated F G p q q)) := by
  unfold selMean
  rw [← pairAvg_mul]
  refine pairAvg_mono fun p => ?_
  unfold separated
  rw [pairAvg_sum (F p) (fun s q => ∑ t ∈ G q, mark (Disjoint s t) *
    mark (Disjoint (s.image p) (t.image q))), mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun s hs => ?_
  have h := avoid_two hn hr s p hg
  rw [(mem_eligiblePairs.mp (hf p hs)).1] at h
  exact h

theorem separated_upper (F G : Selection n r) :
    pairAvg (fun p => pairAvg (fun q => separated F G p q q)) ≤ selMean G * selMean F := by
  unfold selMean
  rw [← pairAvg_mul]
  refine pairAvg_mono fun p => ?_
  rw [mul_comm, ← pairAvg_mul]
  refine pairAvg_mono fun q => ?_
  unfold separated
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun s _ => ?_
  simpa only [sum_const, nsmul_eq_mul, mul_one] using
    (sum_le_sum (s := G q) (f := fun t => mark (Disjoint s t) *
      mark (Disjoint (s.image p) (t.image q))) (g := fun _ => (1:ℝ))
      fun _ _ => mul_le_one₀ (mark_le_one _) (mark_nonneg _) (mark_le_one _))

theorem diagonal_lower (hn : 0 < n) (hr : 0 < r)
    (hf : ∀ p, F p ⊆ eligiblePairs p a) (hg : ∀ p, G p ⊆ eligiblePairs p b) :
    (1 - loss n r a b) * pairAvg (fun p => apart (F p) (G p)) ≤
    pairAvg (fun p => pairAvg (fun q => separated F G p q p)) := by
  rw [← pairAvg_mul]
  refine pairAvg_mono fun p => ?_
  rw [apart_eq, mul_sum]
  unfold separated
  rw [pairAvg_sum (F p) (fun s q => ∑ t ∈ G p, mark (Disjoint s t) *
    mark (Disjoint (s.image p) (t.image q)))]
  refine sum_le_sum fun s hs => ?_
  rw [mul_sum, pairAvg_sum (G p) (fun t q => mark (Disjoint s t) *
    mark (Disjoint (s.image p) (t.image q)))]
  refine sum_le_sum fun t ht => ?_
  rw [pairAvg_mul, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (mark_nonneg _)
  have h := hit_fixed hn hr (s.image p) t
  simp only [mark_not, pairAvg_sub, pairAvg_const, card_image_of_injective _ p.injective,
    (mem_eligiblePairs.mp (hf p hs)).1, (mem_eligiblePairs.mp (hg p ht)).1] at h
  unfold loss
  linarith only [h]

theorem diagonal_upper (F G : Selection n r) :
    pairAvg (fun p => pairAvg (fun q => separated F G p q p)) ≤
      pairAvg (fun p => apart (F p) (G p)) := by
  refine pairAvg_mono fun p => ?_
  refine le_trans ?_ (pairAvg_const n r (apart (F p) (G p))).le
  refine pairAvg_mono fun q => ?_
  rw [apart_eq]
  unfold separated
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    mul_le_of_le_one_right (mark_nonneg _) (mark_le_one _)

theorem apart_bounds (hn : 0 < n) (hr : 0 < r)
    (lf : LocalSel F) (lg : LocalSel G)
    (hf : ∀ p, F p ⊆ eligiblePairs p a) (hg : ∀ p, G p ⊆ eligiblePairs p b) :
    (selMean G - 2 * (loss n r a b * occMean n r b)) * selMean F ≤
      pairAvg (fun p => apart (F p) (G p)) ∧
    (1 - loss n r a b) * pairAvg (fun p => apart (F p) (G p)) ≤ selMean G * selMean F :=
  ⟨(separated_lower hn hr hf hg).trans
    ((pairAvg_separated lf lg).le.trans (diagonal_upper F G)),
   (diagonal_lower hn hr hf hg).trans
    ((pairAvg_separated lf lg).ge.trans (separated_upper F G))⟩

end Virial.RandomMatching
