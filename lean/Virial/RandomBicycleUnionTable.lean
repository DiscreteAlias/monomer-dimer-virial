import Virial.RandomBicycleConnected
import Virial.RandomBicycleTransfer

/-! A single positive sum over connected unmarked restrictions suffices for
the absolute parts of the variance. The multiplicity is exponential only in
the excess, independent of the lengths of degree-two stretches. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle
open Inverse.Lift Overlap

variable {n b N t r : ℕ} {u v : Inverse.Stub n 9 → Fin b}

def strips (n k r : ℕ) : Finset (Datum n) :=
  univ.filter fun a => a.2 ∈ reps a.1 ∧ ClosedRows a.2 a.1 ∧ linked a.2 a.1 ∧
    a.1.card ≤ k ∧ r ≤ excess a.2 a.1

def totalStrips (N : ℕ) (u v : Inverse.Stub n 9 → Fin b) (k r : ℕ) :=
  ∑ a ∈ strips n k r, (2:ℝ)^(12 * excess a.2 a.1) * baseMass N u v a

def joinData (z : Joint n) : Datum n := (z.1.1 ∪ z.1.2,z.2)

theorem fibre_bound (a : Datum n) (hc : ClosedRows a.2 a.1) (K : Kind n) (t : ℕ) :
    ((twoTable t K).filter (fun z => joinData z = a)).card ≤ 2^(12*excess a.2 a.1) := by
  refine le_trans ?_ (decoration_count hc t)
  apply card_le_card_of_injOn (fun z : Joint n => z.1)
  · intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨_,hl,hr,_⟩ := two_row hz
    have he' : z.2 = a.2 := congrArg Prod.snd he
    rw [he'] at hl hr
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hl,hr⟩,congrArg Prod.fst he⟩
  · intro z hz w hw he
    exact Prod.ext he (congrArg (fun d : Datum n => d.2) ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm))

theorem join_mem {K : Kind n} {z : Joint n} (h : z ∈ twoTable t K)
    (hm : (vertices z.2 z.1.1 ∩ vertices z.2 z.1.2).Nonempty)
    (he : (vertices z.2 (z.1.1 ∪ z.1.2)).card + r ≤ (z.1.1 ∪ z.1.2).card) :
    joinData z ∈ strips n (2*t) r := by
  obtain ⟨hp,hl,hr,_⟩ := two_row h
  have h1 := (mem_family.mp hl).1
  have h2 := (mem_family.mp hr).1
  refine mem_filter.mpr ⟨mem_univ _,hp,h1.closed.union h2.closed,
    union_linked h1 h2 hm,joint_size h,?_⟩
  rw [vertices_card] at he
  simp only [joinData,excess]
  omega

theorem both_le_strips {K : Kind n} (hm : ∀ z ∈ twoTable t K,
    joinData z ∈ strips n (2*t) r) :
    bothTotal N u v t K ≤ totalStrips N u v (2*t) r := by
  have hh (z : Joint n) (hz : z ∈ twoTable t K) :
      bothMass N u v z = ∑ a ∈ strips n (2*t) r,
        if joinData z = a then baseMass N u v a else 0 := by
    simp only [sum_ite_eq,sum_ite_eq',hm z hz,if_true]
    <;> rfl
  unfold bothTotal totalStrips
  rw [sum_congr rfl hh,sum_comm]
  refine sum_le_sum fun a ha => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (slotMass_nonneg _ _ _ _ _)
  exact_mod_cast fibre_bound a (mem_filter.mp ha).2.2.1 K t

theorem high_le_strips :
    bothTotal N u v t high ≤ totalStrips N u v (2*t) 3 := by
  apply both_le_strips
  intro z hz
  obtain ⟨_,hl,hr,hh⟩ := two_row hz
  exact join_mem hz (high_meet (mem_family.mp hl).1 (mem_family.mp hr).1 hh) hh

theorem critical_le_strips :
    bothTotal N u v t critical ≤ totalStrips N u v (2*t) 2 := by
  apply both_le_strips
  intro z hz
  obtain ⟨_,_,_,_,hm,he⟩ := two_row hz
  exact join_mem hz hm he.ge

theorem base_le_strips : baseTotal N u v t ≤ totalStrips N u v t 1 := by
  have hs : oneTable n t ⊆ strips n t 1 := by
    intro a ha
    obtain ⟨hp,hf⟩ := one_row ha
    obtain ⟨h,_,he⟩ := mem_family.mp hf
    refine mem_filter.mpr ⟨mem_univ _,hp,h.closed,h.connected,he,?_⟩
    rw [excess,← vertices_card,h.size]
    omega
  refine (sum_le_sum_of_subset_of_nonneg (f := baseMass N u v) hs
    (fun _ _ _ => slotMass_nonneg _ _ _ _ _)).trans (sum_le_sum fun a _ => ?_)
  exact le_mul_of_one_le_left (slotMass_nonneg _ _ _ _ _) (one_le_pow₀ (by norm_num))

end Virial.RandomMatching.Bicycle
