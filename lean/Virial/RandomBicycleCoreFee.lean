import Virial.RandomBicycleCore
import Virial.RandomBicycleExplore
import Virial.RandomBicycleTail

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle.Explore
open Inverse.Lift Inverse.Estimation

variable {n h N b : ℕ} {D : Finset (Vertex n)} {a : Datum n}

theorem core_start (hd : D.card = 2) (ha : a ∈ cores n h) (hc : covers a D) :
    State a ∅ D (front a.2 a.1 D) h := by
  obtain ⟨_,hp,he,_⟩ := mem_filter.mp ha
  refine ⟨hp,hc.2.1,hc.2.2,empty_subset _,?_,hc.1,card_pos.mp (by omega),by simp,
    by rw [sdiff_empty,he]⟩
  intro w hw
  obtain ⟨i,hi⟩ := vertex_live hw
  exact False.elim (notMem_empty _ hi)

theorem front_sub (D : Finset (Vertex n)) (a : Datum n) :
    front a.2 a.1 D ∈ (D ×ˢ (univ : Finset (Fin 9))).powerset :=
  mem_powerset.mpr (fun _ hx => mem_product.mpr ⟨(front_iff.mp hx).2,mem_univ _⟩)

theorem core_price (K : Kernel n N) (hn : 0 < N) (hd : D.card = 2)
    (ha : a ∈ cores n h) :
    reward h N ^ 2 * product K a.2 a.1 ≤ bill K h a ∅ D (front a.2 a.1 D) := by
  obtain ⟨_,_,hs,hv,_⟩ := mem_filter.mp ha
  have hp := yield_pos h N hn
  have hx := product_pos K a.2 a.1
  rw [bill,sdiff_empty,hd,hs,hv,add_comm h,pow_add,
    ← mul_assoc (product K a.2 a.1),mul_div_cancel_right₀ _ (by positivity),mul_comm]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (bend_one _))

theorem seeded (K : Kernel n N) (hn : 0 < N) (h : ℕ) (hd : D.card = 2) :
    ∑ a ∈ (cores n h).filter (fun a => covers a D),
        reward h N ^ 2 * product K a.2 a.1 ≤ 2^18 * pace h h := by
  rw [collect (fun a : Datum n => front a.2 a.1 D) _ _ _ (fun a _ => front_sub D a)]
  calc
    _ ≤ ∑ _A ∈ (D ×ˢ (univ : Finset (Fin 9))).powerset, pace h h := by
      refine sum_le_sum fun A _ => ?_
      let s := ((cores n h).filter (fun a => covers a D)).filter (fun a => front a.2 a.1 D = A)
      have hs (a : Datum n) (ha : a ∈ s) : State a ∅ D A h := by
        obtain ⟨ha,he⟩ := mem_filter.mp ha
        rw [← he]
        exact core_start hd (mem_filter.mp ha).1 (mem_filter.mp ha).2
      have hc : consistent s ∅ := fun _ _ _ _ i hi => False.elim (notMem_empty i hi)
      refine le_trans (sum_le_sum fun a ha => ?_) (estimate K hn le_rfl s _ _ _ hs hc)
      rw [← (mem_filter.mp ha).2]
      exact core_price K hn hd (mem_filter.mp (mem_filter.mp ha).1).1
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_powerset,card_product,hd,card_univ,
        Fintype.card_fin]; norm_num

theorem total_core_price (K : Kernel n N) (hn : 0 < N) (h : ℕ) :
    reward h N ^ 2 * (∑ a ∈ cores n h, product K a.2 a.1) ≤
      ((n:ℝ)+n)^2 * (2^18 * pace h h) := by
  let P := (univ : Finset (Vertex n)).powersetCard 2
  let W := fun a : Datum n => reward h N ^ 2 * product K a.2 a.1
  have hw (a : Datum n) : 0 ≤ W a := mul_nonneg (sq_nonneg _) (product_pos _ _ _)
  rw [mul_sum]
  calc
    _ ≤ ∑ D ∈ P, ∑ a ∈ (cores n h).filter (fun a => covers a D), W a := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_le_sum fun a ha => ?_
      obtain ⟨D,hD,hd⟩ := (mem_filter.mp ha).2.2.2.2
      have hp (u : Finset (Vertex n)) (_ : u ∈ P) : 0 ≤ if covers a u then W a else 0 := by
        split
        · exact hw a
        · exact le_rfl
      simpa only [if_pos hd] using single_le_sum hp hD
    _ ≤ ∑ _D ∈ P, (2:ℝ)^18 * pace h h :=
      sum_le_sum fun D hD => seeded K hn h (mem_powersetCard.mp hD).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hc : P.card ≤ (n+n)^2 := by
        unfold P
        rw [card_powersetCard,card_univ,Fintype.card_sum,Fintype.card_fin]
        refine le_trans ?_ (Nat.descFactorial_le_pow _ _)
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
        (mul_nonneg (by positivity) (pace_pos _ _).le)

end Virial.RandomMatching.Bicycle.Explore
