import Virial.RandomBicycleMasks

/-!
# Exact local probabilities, averaged over deletion and rematching

The formula is uniform over the initial pairing law. For each subset
of prescribed edges designated for rematching, the contribution depends
on the remaining prescribed edges and the size of the preimage union.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle
open Inverse.Estimation Inverse.Lift Inverse.Noise

variable {n d m : ℕ} {p q : Pairing n d} {D R s : EdgeSet n d}

/-- Of M stubs, g must be kept and f must be deleted, with h new
matches prescribed in the rematched pool. -/
def chance (M m g f h : ℕ) : ℝ :=
  if f ≤ m then ((M-(g+f)).choose (m-f) : ℝ) / (M.choose m : ℝ) /
    (m.descFactorial h : ℝ)
  else 0

def designation (p q : Pairing n d) (s R : EdgeSet n d) (m : ℕ) :=
  if retained p q s R then
    chance (n*d) m (s \ R).card (forced p q R).card R.card
  else 0

theorem uniform_deletions (hm : m ≤ n*d) (f : EdgeSet n d → ℝ) :
    expectation (deletions n d m hm) f =
      ((n*d).choose m : ℝ)⁻¹ * ∑ D ∈ univ.powersetCard m, f D := by
  let T : Finset (EdgeSet n d) := univ.powersetCard m
  have he : T.card = (n*d).choose m := by simp [T,card_powersetCard]
  unfold expectation
  rw [← he,mul_sum]
  refine (sum_subset (subset_univ T) (f := fun D =>
    (deletions n d m hm).mass D * f D) (fun D _ hD => ?_)).symm.trans ?_
  · simp only [deletions,uniform,if_neg (show D ∉ univ.powersetCard m from hD),zero_mul]
  · refine sum_congr rfl fun D hD => ?_
    have hd : D ∈ univ.powersetCard m := hD
    simp only [deletions,Inverse.Noise.uniform,if_pos hd,T]

def designated (m : ℕ) (p q : Pairing n d) (s R D : EdgeSet n d) :=
  if s ∩ D = R ∧ maskOK D p q s then (m.descFactorial R.card : ℝ)⁻¹ else 0

theorem designated_sum (p q : Pairing n d) (hr : R ⊆ s) (m : ℕ) :
    ((n*d).choose m : ℝ)⁻¹ * (∑ D ∈ univ.powersetCard m, designated m p q s R D) =
      designation p q s R m := by
  have he : (univ.powersetCard m).filter (fun D => s ∩ D = R ∧ maskOK D p q s) =
      if retained p q s R then masks m (s \ R) (forced p q R) else ∅ := by
    ext D
    rw [mem_filter,mem_powersetCard]
    by_cases h : D.card = m
    · rw [masks_iff hr h]
      by_cases he : retained p q s R <;> simp [he,h]
    · split <;> simp [mem_masks,h]
  rw [show (∑ D ∈ univ.powersetCard m, designated m p q s R D) =
    ∑ _D ∈ (univ.powersetCard m).filter (fun D => s ∩ D = R ∧ maskOK D p q s),
      (m.descFactorial R.card : ℝ)⁻¹ by rw [sum_filter]; rfl,he,designation]
  by_cases ha : retained p q s R
  · rw [if_pos ha,if_pos ha,sum_const,nsmul_eq_mul,masks_card (disjoint_forced ha),chance]
    split <;> simp only [Nat.cast_zero,zero_mul,mul_zero,div_eq_mul_inv]
    ring
  · simp [ha]

theorem mask_average (hm : m ≤ n*d) (p q : Pairing n d) (s : EdgeSet n d) :
    (expectation (deletions n d m hm) fun D =>
      if maskOK D p q s then (m.descFactorial (s ∩ D).card : ℝ)⁻¹ else 0) =
    ∑ R ∈ s.powerset, designation p q s R m := by
  have he (D : EdgeSet n d) :
      (if maskOK D p q s then (m.descFactorial (s ∩ D).card : ℝ)⁻¹ else 0) =
      ∑ R ∈ s.powerset, designated m p q s R D := by
    rw [sum_eq_single_of_mem (s ∩ D) (mem_powerset.mpr inter_subset_left)]
    · simp [designated]
    · exact fun R _ h => by simp [designated,Ne.symm h]
  rw [uniform_deletions]
  simp_rw [he]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun R hR => designated_sum _ _ (mem_powerset.mp hR) _

theorem local_probability (P : Law (Pairing n d)) (hm : m ≤ n*d)
    (q : Pairing n d) (s : EdgeSet n d) :
    Inverse.Lift.weight (raw P m hm) q s =
      expectation P (fun p => ∑ R ∈ s.powerset, designation p q s R m) := by
  rw [raw_probability]
  unfold expectation
  conv_lhs => simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  dsimp only
  rw [← mask_average hm]
  unfold expectation
  rw [mul_sum]
  exact sum_congr rfl fun D _ => by rw [mul_left_comm]

end Virial.RandomMatching.Bicycle
