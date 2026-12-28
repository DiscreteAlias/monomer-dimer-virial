import Virial.RandomCore

/-!
# Lift an inventory estimate to a coupling of the original sample

The first space is finite. The target inventory may have infinite support.
The construction matches the common mass at each inventory, then takes the
product of the two remainders with the correct normalization.
-/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Inventory

variable {α β : Type*} [Fintype α]

def pushed (f : α → β) (p : α → ℝ) (z : β) : ℝ :=
  ∑ x, if f x = z then p x else 0

theorem pushed_sum (f : α → β) (p : α → ℝ) (S : Finset β) :
    ∑ z ∈ S, pushed f p z = ∑ x, if f x ∈ S then p x else 0 := by
  unfold pushed
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by simp

theorem pushed_total (f : α → β) (p : α → ℝ) :
    HasSum (pushed f p) (∑ x, p x) := by
  have he : ∑ z ∈ univ.image f, pushed f p z = ∑ x, p x := by
    rw [pushed_sum]
    exact sum_congr rfl fun x _ => if_pos (mem_image_of_mem f (mem_univ x))
  rw [← he]
  apply hasSum_sum_of_ne_finset_zero
  intro z hz
  unfold pushed
  refine sum_eq_zero fun x hx => ?_
  exact if_neg (fun h => hz (mem_image.mpr ⟨x,hx,h⟩))

/-- It suffices to control events contained in the finite image of f. -/
theorem couple (f : α → β) (p : α → ℝ) (ν : β → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hpt : ∑ x, p x = 1)
    (hv : ∀ z, 0 ≤ ν z) (hvt : HasSum ν 1) {ε : ℝ}
    (ht : ∀ S : Finset β, S ⊆ univ.image f →
      (∑ x, if f x ∈ S then p x else 0) - ∑ z ∈ S, ν z ≤ ε) :
    ∃ J : α → β → ℝ, (∀ x z, 0 ≤ J x z) ∧ (∀ x, HasSum (J x) (p x)) ∧
      (∀ z, ∑ x, J x z = ν z) ∧ 1 - ε ≤ ∑ x, J x (f x) := by
  let q := pushed f p
  let a := fun z => min (q z) (ν z)
  let w := fun x => p x * (a (f x) / q (f x))
  have hq (z : β) : 0 ≤ q z := by
    unfold q pushed
    refine sum_nonneg fun x _ => ?_
    split
    · exact hp x
    · exact le_rfl
  have ha (z : β) : 0 ≤ a z := le_min (hq z) (hv z)
  have hw (x : α) : 0 ≤ w x := mul_nonneg (hp _) (div_nonneg (ha _) (hq _))
  have hw' (x : α) : w x ≤ p x := by
    apply mul_le_of_le_one_right (hp x)
    exact div_le_one_of_le₀ (min_le_left _ _) (hq _)
  have hf (z : β) : pushed f w z = a z := by
    calc
      _ = q z * (a z / q z) := by
        unfold q pushed
        rw [sum_mul]
        refine sum_congr rfl fun x _ => ?_
        by_cases h : f x = z
        · subst z
          simp [w,q,pushed]
        · simp [h]
      _ = _ := by
        rcases (hq z).eq_or_lt with h|h
        · have hh := (ha z).antisymm ((min_le_left (q z) (ν z)).trans h.ge)
          simp [h.symm,hh.symm]
        · exact mul_div_cancel₀ _ h.ne'
  let S := (univ.image f).filter fun z => ν z < q z
  let L := 1 - ∑ x, w x
  let d := fun x => p x - w x
  let b := fun z => ν z - a z
  have hd (x : α) : 0 ≤ d x := sub_nonneg.mpr (hw' x)
  have hb (z : β) : 0 ≤ b z := sub_nonneg.mpr (min_le_right _ _)
  have hdt : ∑ x, d x = L := by simp only [d,L,sum_sub_distrib,hpt]
  have hL : 0 ≤ L := by
    rw [← hdt]
    exact sum_nonneg fun x _ => hd x
  have hbt : HasSum b L := by
    have he : pushed f w = a := funext hf
    have ht' := hvt.sub (pushed_total f w)
    rw [he] at ht'
    exact ht'
  have hsmall : L ≤ ε := by
    have h₁ := ht S (filter_subset _ _)
    rw [← pushed_sum,← sum_sub_distrib] at h₁
    have h₂ : (∑ z ∈ univ.image f, (q z - a z)) = L := by
      simp only [q,← hf,sum_sub_distrib,pushed_sum,L]
      have h₃ (x : α) : f x ∈ univ.image f := mem_image_of_mem f (mem_univ x)
      simp only [h₃,if_true,hpt]
    rw [← h₂]
    refine le_trans (le_of_eq ?_) h₁
    symm
    calc
      _ = ∑ z ∈ S, (q z - a z) := by
        refine sum_congr rfl fun z hz => ?_
        rw [show a z = ν z from min_eq_right (mem_filter.mp hz).2.le]
        rfl
      _ = _ := by
        refine sum_subset (filter_subset _ _) fun z hz hn => ?_
        have h : q z ≤ ν z := le_of_not_gt (fun h => hn (mem_filter.mpr ⟨hz,h⟩))
        rw [show a z = q z from min_eq_left h,sub_self]
  let J := fun x z => (if f x = z then w x else 0) + (d x / L) * b z
  have hrem (x : α) (z : β) := mul_nonneg (div_nonneg (hd x) hL) (hb z)
  refine ⟨J,?_,?_,?_,?_⟩
  · intro x z
    unfold J
    refine add_nonneg ?_ (hrem x z)
    split
    · exact hw x
    · exact le_rfl
  · intro x
    have hd' : d x / L * L = d x := by
      rcases hL.eq_or_lt with h|h
      · have h₁ : d x ≤ L := (single_le_sum (f := d) (fun i _ => hd i) (mem_univ x)).trans_eq hdt
        have hx := le_antisymm (h₁.trans h.ge) (hd x)
        simp [hx]
      · exact div_mul_cancel₀ _ h.ne'
    have hw₁ : HasSum (fun z => if f x = z then w x else 0) (w x) := by
      have ht' : HasSum (fun z => if f x = z then w x else 0)
          (∑ z ∈ ({f x} : Finset β), if f x = z then w x else 0) := by
        apply hasSum_sum_of_ne_finset_zero
        intro z hz
        exact if_neg (fun h => hz (mem_singleton.mpr h.symm))
      simpa using ht'
    have ht' := hw₁.add (hbt.mul_left (d x / L))
    rw [hd',show w x + d x = p x by unfold d; ring] at ht'
    exact ht'
  · intro z
    have hb' : L / L * b z = b z := by
      rcases hL.eq_or_lt with h|h
      · have h₁ := le_hasSum hbt z (fun j _ => hb j)
        have hz := le_antisymm (h₁.trans h.ge) (hb z)
        simp [hz]
      · rw [div_self h.ne',one_mul]
    unfold J
    rw [sum_add_distrib, ← sum_mul, ← sum_div, hdt,hb']
    change pushed f w z + b z = _
    rw [hf]
    unfold b
    ring
  · have hh : ∑ x, w x ≤ ∑ x, J x (f x) := by
      refine sum_le_sum fun x _ => ?_
      simp only [J,if_true]
      exact le_add_of_nonneg_right (hrem _ _)
    unfold L at hsmall
    linarith

end Virial.RandomMatching.Inventory
