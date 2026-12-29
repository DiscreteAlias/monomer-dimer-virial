import Virial.RandomBicycleSymmetry
import Virial.RandomBicyclePermute
import Virial.RandomBicycleSeparate

/-! Control of the collision loss for two independently labelled
supports. The signed summands are bounded only on colliding pairs. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle
open Inverse.Bass Inverse.Lift

variable {n N t : ℕ} {F : Base 9} (C : Chart F n N)

def totalAt (t : ℕ) (x : Vertex n) :=
  ∑ a ∈ oneTable n t, if x ∈ vertices a.2 a.1 then baseMass N C.source C.target a else 0

theorem chart_move {e f : Shuffle n}
    (he : ∀ i, C.vertex (.inl (e i)) = C.vertex (.inl i))
    (hf : ∀ i, C.vertex (.inr (f i)) = C.vertex (.inr i))
    (a : Datum n) :
    baseMass N C.source C.target (move e f a) = baseMass N C.source C.target a := by
  have hl (x : Inverse.Stub n 9) : C.source (stubs e x) = C.source x := by
    rcases x with ⟨i,j⟩
    change Chart.label F (C.vertex (.inl (e i)),C.near (.inl (e i)) j) =
      Chart.label F (C.vertex (.inl i),C.near (.inl i) j)
    rw [he,near_eq C (he i)]
  have hr (x : Inverse.Stub n 9) : C.target (stubs f x) = C.target x := by
    rcases x with ⟨i,j⟩
    change Chart.label F (C.near (.inr (f i)) j,C.vertex (.inr (f i))) =
      Chart.label F (C.near (.inr i) j,C.vertex (.inr i))
    rw [hf,near_eq C (hf i)]
  change (∏ x ∈ a.1.image (stubs e), (poolPrice N + oldPrice N C.source C.target
      (move e f a).2 x)) = _
  rw [prod_image (stubs e).injective.injOn]
  refine prod_congr rfl fun i hi => ?_
  simp only [oldPrice,move_apply e f a hi,hl,hr]

theorem totalAt_le {x y : Vertex n} (he : C.vertex x = C.vertex y) (t : ℕ) :
    totalAt C t x ≤ totalAt C t y := by
  obtain ⟨e,f,hg,hl,hr⟩ := chart_swap C he
  change tags e f x = y at hg
  subst y
  let W (z : Datum n) := if tags e f x ∈ vertices z.2 z.1 then
    baseMass N C.source C.target z else 0
  have hsub : (oneTable n t).image (move e f) ⊆ oneTable n t := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact move_mem e f hj
  calc
    _ = ∑ i ∈ (oneTable n t).image (move e f), W i := by
      rw [sum_image (move_inj e f)]
      refine sum_congr rfl fun i _ => ?_
      simp only [W,move_vertex,chart_move C hl hr]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by
      unfold W
      split
      · exact base_nonneg _ _ _ _
      · exact le_rfl)

theorem totalAt_bound (t : ℕ) (x : Vertex n) :
    (N:ℝ) * totalAt C t x ≤ t * baseTotal N C.source C.target t := by
  calc
    _ = ∑ _y ∈ sameFiber C x, totalAt C t x := by rw [sum_const,nsmul_eq_mul,sameFiber_card]
    _ ≤ ∑ y ∈ sameFiber C x, totalAt C t y :=
      sum_le_sum fun _ hy => totalAt_le C (sameFiber_vertex C hy) t
    _ ≤ _ := by
      unfold totalAt baseTotal
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun a ha => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (base_nonneg _ _ _ _)
      have hw : ((sameFiber C x).filter fun y => y ∈ vertices a.2 a.1) ⊆ vertices a.2 a.1 :=
        fun _ hy => (mem_filter.mp hy).2
      obtain ⟨hs,_,hk⟩ := mem_family.mp (one_row ha).2
      exact Nat.cast_le.mpr ((card_le_card hw).trans (by have := hs.size; omega))

theorem meet_bound {a : Datum n} (ha : a ∈ oneTable n t) :
    (N:ℝ) * (∑ b ∈ oneTable n t,
      if ¬ separate a b then baseMass N C.source C.target b else 0) ≤
      (t:ℝ)^2 * baseTotal N C.source C.target t := by
  have hc : (vertices a.2 a.1).card ≤ t := by
    obtain ⟨hs,_,hk⟩ := mem_family.mp (one_row ha).2
    have := hs.size
    omega
  calc
    _ ≤ (N:ℝ) * ∑ x ∈ vertices a.2 a.1, totalAt C t x := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold totalAt
      rw [sum_comm]
      refine sum_le_sum fun b _ => ?_
      have hp (x : Vertex n) (_ : x ∈ vertices a.2 a.1) :
          0 ≤ if x ∈ vertices b.2 b.1 then baseMass N C.source C.target b else 0 := by
        split
        · exact base_nonneg _ _ _ _
        · exact le_rfl
      split
      next h =>
        obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp h
        simpa only [if_pos hy] using single_le_sum hp hx
      next => exact sum_nonneg hp
    _ ≤ ∑ _x ∈ vertices a.2 a.1, (t:ℝ) * baseTotal N C.source C.target t := by
      rw [mul_sum]
      exact sum_le_sum fun x _ => totalAt_bound C t x
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,sq,mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
        (mul_nonneg (by positivity) (sum_nonneg fun _ _ => base_nonneg _ _ _ _))

theorem lost_bound (t : ℕ) :
    (N:ℝ) * lost N C.source C.target t ≤
      (t:ℝ)^2 * (baseTotal N C.source C.target t)^2 := by
  rw [lost,touching,sum_filter,sum_product,mul_sum,sq (baseTotal _ _ _ _),mul_left_comm]
  conv_rhs => lhs; unfold baseTotal
  rw [sum_mul]
  refine sum_le_sum fun a ha => ?_
  have hx := mul_le_mul_of_nonneg_left (meet_bound C ha) (base_nonneg N C.source C.target a)
  rw [← sum_filter] at hx
  simp only [← sum_filter]
  rw [← mul_sum,mul_left_comm]
  exact hx

end Virial.RandomMatching.Bicycle
