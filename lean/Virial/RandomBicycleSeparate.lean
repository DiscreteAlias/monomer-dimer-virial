import Virial.RandomBicycleMerge
import Virial.RandomBicycleTransfer

/-! In the product law, the only difference between the disjoint
signed contribution and the square of the single sum consists of
two independently labelled supports touching at a vertex. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle

variable {n N b t : ℕ} {u v : Inverse.Stub n 9 → Fin b}

theorem mass_cut (s : EdgeSet n 9) (p : Pairing n 9) :
    slotMass N u v (cut s p) s = slotMass N u v p s := by
  refine prod_congr rfl fun i hi => ?_
  simp only [oldPrice,cut_eq s p i hi]

theorem split_mass {a : Joint n} (ha : a ∈ twoTable t apart) :
    bothMass N u v a = baseMass N u v (splitData a).1 * baseMass N u v (splitData a).2 := by
  obtain ⟨_,_,_,_,he⟩ := two_row ha
  have hd := separate_edges (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp he))
  simp only [bothMass,splitData,baseMass,mass_cut]
  exact prod_union hd

theorem split_value (a : Joint n) :
    jointValue t a = value t (splitData a).1 * value t (splitData a).2 := by
  simp only [jointValue,value,splitData,same_weight (cut_eq _ _) t]

theorem sum_split (f : Datum n → ℝ) :
    (∑ a ∈ twoTable t apart, bothMass N u v a * (f (splitData a).1 * f (splitData a).2)) =
    ∑ z ∈ apartTable n t, (baseMass N u v z.1 * f z.1) * (baseMass N u v z.2 * f z.2) := by
  refine sum_bij (fun a _ => splitData a) (fun _ ha => split_mem ha)
    (fun _ ha _ hb h => split_inj ha hb h) (by
      intro y hy
      obtain ⟨z,hz,he⟩ := split_surj hy
      exact ⟨z,hz,he⟩) ?_
  intro a ha
  rw [split_mass ha]
  ring

theorem separate_total :
    bothTotal N u v t apart =
      ∑ z ∈ apartTable n t, baseMass N u v z.1 * baseMass N u v z.2 := by
  simpa only [mul_one,bothTotal] using
    (sum_split (t := t) (N := N) (u := u) (v := v) (fun _ => 1))

theorem separate_signed :
    signedBoth N u v t apart =
      ∑ z ∈ apartTable n t, (baseMass N u v z.1 * value t z.1) *
        (baseMass N u v z.2 * value t z.2) := by
  unfold signedBoth
  simp_rw [split_value]
  exact sum_split _

def touching (n t : ℕ) :=
  (oneTable n t ×ˢ oneTable n t).filter fun z => ¬ separate z.1 z.2

theorem square_split (t : ℕ) (f : Datum n → ℝ) :
    (∑ a ∈ oneTable n t, f a)^2 = (∑ z ∈ apartTable n t, f z.1 * f z.2) +
      ∑ z ∈ touching n t, f z.1 * f z.2 := by
  rw [apartTable,touching,sum_filter_add_sum_filter_not,sum_product,sq,sum_mul]
  simp_rw [mul_sum]

def lost (N : ℕ) (u v : Inverse.Stub n 9 → Fin b) (t : ℕ) :=
  ∑ z ∈ touching n t, baseMass N u v z.1 * baseMass N u v z.2

theorem base_nonneg (N : ℕ) (u v : Inverse.Stub n 9 → Fin b) (a : Datum n) :
    0 ≤ baseMass N u v a := slotMass_nonneg _ _ _ _ _

theorem separate_le :
    bothTotal N u v t apart ≤ (baseTotal N u v t)^2 := by
  rw [baseTotal,square_split,separate_total]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ =>
    mul_nonneg (base_nonneg _ _ _ _) (base_nonneg _ _ _ _))

theorem separate_error :
    |signedBoth N u v t apart - (signedBase N u v t)^2| ≤ lost N u v t * polyWeight t ^ 2 := by
  rw [signedBase,square_split,separate_signed,← sub_sub,sub_self,zero_sub,abs_neg,lost,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hz).1
  have hl : |value t z.1| ≤ polyWeight t := weight_bound (one_row ha).2
  have hr : |value t z.2| ≤ polyWeight t := weight_bound (one_row hb).2
  rw [mul_mul_mul_comm,abs_mul,abs_of_nonneg
    (mul_nonneg (base_nonneg _ _ _ _) (base_nonneg _ _ _ _)),abs_mul,sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hl hr (abs_nonneg _) ((abs_nonneg _).trans hl))
    (mul_nonneg (base_nonneg _ _ _ _) (base_nonneg _ _ _ _))

end Virial.RandomMatching.Bicycle
