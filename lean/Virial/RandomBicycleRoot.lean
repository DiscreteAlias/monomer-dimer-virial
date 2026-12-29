import Virial.RandomBicycleExplore
import Virial.RandomBicycleMatrix

/-! Start the exploration at any occupied vertex, allowing every initial
set of ports. Convert the tilted bound back to a tail in the excess. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle.Explore
open Overlap Inverse.Lift Inverse.Estimation

variable {n k N r b : ℕ} {a : Datum n} {w : Vertex n}

theorem start (ha : a ∈ strips n k r) (hw : w ∈ vertices a.2 a.1) :
    State a ∅ {w} (pack w (slots a.2 a.1 w)) k := by
  obtain ⟨_,hp,hc,hl,he,_⟩ := mem_filter.mp ha
  have hcn : Reached a.2 a.1 {w} := by
    intro u hu hu'
    by_cases hh : u = a.1
    · exact ⟨w,by rw [hh]; exact hw,Or.inl (mem_singleton_self _)⟩
    obtain ⟨z,hz,hz'⟩ := hl u hu hu' hh
    exact ⟨z,hz,Or.inr hz'⟩
  refine ⟨hp,(fun _ hh _ => deg_ge hc hh),hcn,empty_subset _,?_,singleton_subset_iff.mpr hw,
    singleton_nonempty _,?_,by simpa using he⟩
  · intro z hz
    obtain ⟨i,hi⟩ := vertex_live hz
    exact False.elim (notMem_empty _ hi)
  · ext x
    simp only [sdiff_empty,front_iff,mem_singleton,mem_pack,slots_iff]
    exact ⟨fun h => ⟨h.2,by rw [← h.2]; exact h.1⟩,
      fun h => ⟨by have hh := h.2; rw [← h.1] at hh; exact hh,h.1⟩⟩

theorem rooted (K : Kernel n N) (hn : 0 < N) (w : Vertex n) (k r : ℕ) :
    (∑ a ∈ (strips n k r).filter (fun a => w ∈ vertices a.2 a.1),
      bill K k a ∅ {w} (pack w (slots a.2 a.1 w))) ≤ 512 * pace k k := by
  rw [collect (fun a : Datum n => slots a.2 a.1 w) univ _ _ (fun _ _ => mem_univ _)]
  calc
    _ ≤ ∑ _S : Finset (Fin 9), pace k k := by
      refine sum_le_sum fun S _ => ?_
      let s := ((strips n k r).filter (fun a => w ∈ vertices a.2 a.1)).filter
        (fun a => slots a.2 a.1 w = S)
      have hs (a : Datum n) (ha : a ∈ s) : State a ∅ {w} (pack w S) k := by
        obtain ⟨ha,he⟩ := mem_filter.mp ha
        rw [← he]
        exact start (mem_filter.mp ha).1 (mem_filter.mp ha).2
      have hc : consistent s ∅ := fun _ _ _ _ i hi => False.elim (notMem_empty i hi)
      refine le_trans (le_of_eq ?_) (estimate K hn le_rfl s _ _ _ hs hc)
      refine sum_congr rfl fun a ha => ?_
      rw [(mem_filter.mp ha).2]
    _ = _ := by simp [nsmul_eq_mul]

theorem power_tail (h : (4096:ℝ) ≤ reward k N) {e : ℕ} (he : r ≤ e) :
    reward k N ^ (r+1) * (2:ℝ)^(12*e) ≤ 4096^r * reward k N ^ (e+1) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le he
  have hw : 0 ≤ reward k N := by linarith
  rw [pow_mul,show (2:ℝ)^12 = 4096 by norm_num,pow_add (4096:ℝ),
    show r+d+1 = r+1+d by omega,pow_add (reward k N) (r+1)]
  have hh := pow_le_pow_left₀ (by norm_num) h d
  linarith only [mul_le_mul_of_nonneg_left hh
    (show 0 ≤ (4096:ℝ)^r * reward k N ^ (r+1) by positivity)]

theorem root_tail (K : Kernel n N) (hr : 0 < r) (h : (4096:ℝ) ≤ reward k N)
    (ha : a ∈ strips n k r) (w : Vertex n) :
    reward k N^(r+1) * ((2:ℝ)^(12*excess a.2 a.1) * product K a.2 a.1) ≤
      4096^r * bill K k a ∅ {w} (pack w (slots a.2 a.1 w)) := by
  have hE := (mem_filter.mp ha).2.2.2.2.2
  have hz : 0 < reward k N := by linarith
  have hc : a.1.card + 1 = excess a.2 a.1 + 1 + (vertices a.2 a.1).card := by
    simp only [excess,← vertices_card] at hE ⊢
    omega
  have hp := product_pos K a.2 a.1
  unfold bill
  rw [sdiff_empty,card_singleton,hc,pow_add _ (excess a.2 a.1 + 1),
    ← mul_assoc (product K a.2 a.1),mul_div_cancel_right₀ _ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (bend_one k))) (by positivity))
  linarith only [mul_le_mul_of_nonneg_right (power_tail h hE) hp]

theorem occupied (ha : a ∈ strips n k r) (hr : 0 < r) :
    (vertices a.2 a.1).Nonempty := by
  have ht := (mem_filter.mp ha).2.2.2.2.2
  unfold excess at ht
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < a.1.card by omega)
  exact ⟨_,left_vertex a.2 hi⟩

end Virial.RandomMatching.Bicycle.Explore
