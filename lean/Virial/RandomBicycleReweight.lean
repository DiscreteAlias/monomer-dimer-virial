import Virial.RandomBicycleFresh
import Virial.RandomBicycleTableVariance

/-! Exact removal of injectivity for the new vertices of a critical pair.
Use a common labelling constraint on the two extensions and a single
correction, before cancellation. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle
open Inverse.Bass Inverse.Lift

variable {n N k t b j : ℕ} {F : Base 9}

def inflate (old : Finset (Fin b × Fin N)) (base : Fin j → Fin b) :=
  (N:ℝ)^j * ((choices old base).card:ℝ)⁻¹

theorem inflate_near (old : Finset (Fin b × Fin N)) (base : Fin j → Fin b)
    (hk : old.card + j ≤ k) (hn : k < N) (hd : loss k N ≤ 1/2) :
    Near (2*loss k N) (inflate old base) 1 := by
  have hp : 0 < (N:ℝ)^j := pow_pos (by exact_mod_cast (show 0 < N by omega)) _
  have h := ((choices_estimate old base hk hn).inverse hp hd).scale hp.le
  rwa [mul_inv_cancel₀ hp.ne'] at h

theorem inflate_exact (old : Finset (Fin b × Fin N)) (base : Fin j → Fin b)
    (hk : old.card + j ≤ k) (hn : k < N) (hd : loss k N ≤ 1/2) (z : ℝ) :
    (∑ _x ∈ choices old base, inflate old base * (z/(N:ℝ)^(j+2))) = z/(N:ℝ)^2 := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hc : 0 < ((choices old base).card:ℝ) :=
    (mul_pos (by linarith : 0 < 1-loss k N) (by positivity)).trans_le
      (choices_estimate old base hk hn).ge
  rw [sum_const,nsmul_eq_mul,inflate,pow_add]
  field_simp

def shared (a : Joint n) := vertices a.2 a.1.1 ∩ vertices a.2 a.1.2
def sites (a : Joint n) := vertices a.2 (a.1.1 ∪ a.1.2) \ shared a

def coordinates (C : Chart F n N) (a : Joint n) : Fin (sites a).card → Fin F.order :=
  fun i => C.vertex (((Fintype.equivOfCardEq (α := ↥(sites a)) (β := Fin (sites a).card)
    (by rw [Fintype.card_coe,Fintype.card_fin])).symm i).val)

def correction (C : Chart F n N) (a : Joint n) :=
  inflate ((shared a).image C.coords) (coordinates C a)

theorem fresh_count {a : Joint n} (ha : a ∈ twoTable t critical) :
    (sites a).card + (shared a).card + 2 = (a.1.1 ∪ a.1.2).card := by
  have hsub : shared a ⊆ vertices a.2 (a.1.1 ∪ a.1.2) :=
    inter_subset_left.trans (vertices_mono _ subset_union_left)
  have he := (two_row ha).2.2.2.2.2
  rw [sites,card_sdiff_of_subset hsub]
  have hle := card_le_card hsub
  omega

theorem correction_near (C : Chart F n N) (hn : 2*t < N) (hd : loss (2*t) N ≤ 1/2)
    {a : Joint n} (ha : a ∈ twoTable t critical) :
    Near (2*loss (2*t) N) (correction C a) 1 := by
  apply inflate_near _ _ _ hn hd
  rw [card_image_of_injective _ C.coords.injective]
  have hsize := joint_size ha
  have := fresh_count ha
  omega

def idealCritical (C : Chart F n N) (t : ℕ) :=
  ∑ a ∈ twoTable t critical,
    correction C a * (bothMass N C.source C.target a * jointValue t a)

theorem critical_correction (C : Chart F n N) (hn : 2*t < N) (hd : loss (2*t) N ≤ 1/2) :
    |signedBoth N C.source C.target t critical - idealCritical C t| ≤
      2*loss (2*t) N * (bothTotal N C.source C.target t critical * polyWeight t^2) := by
  rw [abs_sub_comm,idealCritical,signedBoth]
  refine relative_error _ _ _ (mul_nonneg (by norm_num) (loss_nonneg _ _)) ?_ ?_
  · intro a ha
    simpa only [one_mul] using (correction_near C hn hd ha).signed
      (bothMass N C.source C.target a * jointValue t a)
  · rw [bothTotal,sum_mul]
    refine sum_le_sum fun a ha => ?_
    have hp : 0 ≤ bothMass N C.source C.target a := slotMass_nonneg _ _ _ _ _
    rw [abs_mul,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (joint_value_bound ha) hp

end Virial.RandomMatching.Bicycle
