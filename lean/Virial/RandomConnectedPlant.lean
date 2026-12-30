import Virial.RandomConnectedTaylor
import Virial.RandomNoiseMixture

/-!
# Planting with a prescribed anchor

Under the typed matching law, first lock the anchor pairs and then force
the remaining pairs by swaps. All identities below are before conditioning
on simplicity. A zero-probability anchor has zero rate.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

variable {n r m : ℕ} {P : Law (Pairing n r)} {A : ℝ}

variable {u a : Prescription n r}

theorem plant_append (s t : Prescription n r) (p : Pairing n r) :
    force (s ++ t) p = force s (force t p) := by
  induction s with
  | nil => rfl
  | cons e s ih => simp only [List.cons_append, force, ih]

/-- Every realization of a full prescription includes its anchor. -/
def Anchor (u a : Prescription n r) := ∀ p : Pairing n r, Fits a p → Fits u p

theorem anchor_of_subset {s t : EdgeSet n r} (h : s ⊆ t) (p : Pairing n r) :
    Anchor (word p s) (word p t) := by
  intro q hq
  exact (word_fits_iff _ _ _).mpr fun x hx => (word_fits_iff _ _ _).mp hq x (h hx)

theorem anchor_le (h : Anchor u a) (P : Law (Pairing n r)) : prob P a ≤ prob P u := by
  unfold prob expectation
  refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg p)
  by_cases hp : Fits a p
  · simp only [if_pos hp, if_pos (h p hp), le_refl]
  · simp only [if_neg hp]
    split <;> norm_num

/-- Joint kernel evaluated on any test of both pairings. -/
def planted (P : Law (Pairing n r)) (u a : Prescription n r)
    (f : Pairing n r → Pairing n r → ℝ) :=
  expectation P fun p => f (force u p) (force a (force u p))

theorem planted_left (hP : Blocks P A) (u a : Prescription n r) (f : Pairing n r → ℝ) :
    prob P u * planted P u a (fun p _ => f p) =
      expectation P (fun p => if Fits u p then f p else 0) :=
  (force_condition hP u f).symm

theorem planted_right (hP : Blocks P A) (h : Anchor u a) (f : Pairing n r → ℝ) :
    prob P a * planted P u a (fun _ p => f p) =
      expectation P (fun p => if Fits a p then f p else 0) := by
  have he (p : Pairing n r) : Fits (a ++ u) p ↔ Fits a p := by
    constructor
    · exact fun hp e he => hp e (List.mem_append.mpr (Or.inl he))
    · intro hp e he
      rcases List.mem_append.mp he with ha|hu
      · exact hp e ha
      · exact h p hp e hu
  have hw : prob P (a ++ u) = prob P a := by simp only [prob,he]
  have ht := force_condition hP (a ++ u) f
  rw [hw] at ht
  simpa only [he, plant_append, planted] using ht.symm

/-- Exact change of measure from an observed anchor to the whole pattern. -/
theorem conditional_plant (hP : Blocks P A) (h : Anchor u a) (f : Pairing n r → ℝ) :
    (prob P a / prob P u) *
      expectation P (fun p => if Fits u p then f (force a p) else 0) =
    expectation P (fun p => if Fits a p then f p else 0) := by
  rw [force_condition hP u (fun p => f (force a p)), ← planted_right hP h f, ← mul_assoc]
  have hc : prob P a / prob P u * prob P u = prob P a := by
    by_cases hu : prob P u = 0
    · have ha := le_antisymm ((anchor_le h P).trans_eq hu) (Lift.nonneg P a)
      simp [ha]
    · exact div_mul_cancel₀ _ hu
  rw [hc]
  rfl

/-- The comparison keeps the two tests separate. They may read different
auxiliary data on the two pairings. -/
theorem birth_death (hP : Blocks P A) (h : Anchor u a)
    (f g : Pairing n r → ℝ) :
    (prob P a / prob P u) * expectation P (fun p => if Fits u p then f p else 0) -
      expectation P (fun p => if Fits a p then g p else 0) =
    prob P a * planted P u a (fun p q => f p - g q) := by
  rw [← planted_left hP u a f, ← planted_right hP h g, ← mul_assoc]
  have hc : prob P a / prob P u * prob P u = prob P a := by
    by_cases hu : prob P u = 0
    · have ha := le_antisymm ((anchor_le h P).trans_eq hu) (Lift.nonneg P a)
      simp [ha]
    · exact div_mul_cancel₀ _ hu
  rw [hc, ← mul_sub]
  simp only [planted,expectation,mul_sub,sum_sub_distrib]

/-- Instantiation at a fixed pair of masks, including the rematching pool. -/
theorem pool_birth_death {b : ℕ} (c : Stub n r → Fin b) (D : EdgeSet n r)
    (p : Pairing n r) (hc : Noise.large (Noise.pooled c D) A)
    (h : Anchor u a) (f g : Pairing n r → ℝ) :
    let Q := Noise.scatter (Noise.pooled c D) p
    (prob Q a / prob Q u) * expectation Q (fun q => if Fits u q then f q else 0) -
      expectation Q (fun q => if Fits a q then g q else 0) =
    prob Q a * planted Q u a (fun q z => f q - g z) :=
  birth_death (Noise.block_scatter p hc) h f g

/-- Signed net change in the count of physical cycles at the indicated
length, including removal of the planted copy. -/
def jump (i j : Fin m) (a : Prescription n r) (p : Pairing n r) : ℝ :=
  (Lift.counts (force a p) m j : ℝ) - (if j = i then 1 else 0) - Lift.counts p m j

theorem jump_death {i : Fin m} (ha : a ∈ words n r i) (j : Fin m) (p : Pairing n r) :
    jump i j a p =
      (death (Lift.counts (force a p) m) i j : ℝ) - Lift.counts p m j := by
  obtain ⟨q,s,hs,rfl⟩ := mem_circuitPatterns.mp ha
  have ht : 1 ≤ Lift.counts (force (word q s) p) m i :=
    card_pos.mpr ⟨s,forced_circuit hs p⟩
  by_cases hj : j = i
  · subst j
    simp [jump,death,putAt,Nat.cast_sub ht]
  · simp [jump,death,putAt,hj]

/-- The unnormalized signed drift is covariance less its Poisson diagonal.
The count is the graph observable, with no independence postulate. -/
theorem jump_covariance (hP : Blocks P A) (i j : Fin m) :
    (∑ a ∈ words n r i, prob P a * expectation P (jump i j a)) =
    expectation P (fun p => (Lift.counts p m i : ℝ) * Lift.counts p m j) -
      Lift.mean P i * Lift.mean P j - Lift.mean P i * (if j = i then 1 else 0) := by
  rw [size_bias hP i (fun p => (Lift.counts p m j : ℝ)), mean_exact hP j]
  unfold Lift.mean
  rw [sum_mul, sum_mul, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  have he (b : ℝ) : expectation P (fun _ => b) = b := by
    simp only [expectation, ← sum_mul, Lift.total, one_mul]
  rw [← mul_sub, ← mul_sub]
  have hc : expectation P (fun _ => if j = i then (1:ℝ) else 0) =
      (if j = i then 1 else 0) := he _
  apply congrArg (prob P a * ·)
  simp only [jump,expectation,mul_sub,sum_sub_distrib] at hc ⊢
  rw [hc]
  ring

end Virial.RandomMatching.Connected
