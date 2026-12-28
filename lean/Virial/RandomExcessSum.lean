import Virial.RandomDoubleMean
import Virial.RandomExcess
import Virial.RandomExcessAverage

/-! Summing the occupied-row layers by a geometric ratio, separately at
even and odd orders. Constants are chosen for a uniform growing range. -/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Excess

variable {n r e a : ℕ}

def loss (n r e : ℕ) : ℝ := 4 * (r:ℝ)^2 * e^3 / n

def topWeight (n r e a : ℕ) : ℝ :=
  doubleLead n r a * (2 * (e:ℝ) * r)^(e-2*a)

def block (n r e j : ℕ) : ℝ := ∑ s ∈ layer n r e j, |rowWt s|

theorem block_bound (n r e a : ℕ) : block n r e a ≤ topWeight n r e a := by
  have hc : (n.choose a:ℝ) ≤ (n:ℝ)^a / a.factorial := by
    rw [le_div_iff₀ (by exact_mod_cast Nat.factorial_pos a : (0:ℝ) < a.factorial), mul_comm]
    exact_mod_cast (show a.factorial * n.choose a ≤ n^a by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow _ _)
  refine (layer_mass n r e a).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [doubleLead, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem topWeight_nonneg (n r e a : ℕ) : 0 ≤ topWeight n r e a := by
  unfold topWeight doubleLead
  positivity

theorem topWeight_step (hr : 3 ≤ r) (hn : 0 < n) (ha : 2*(a+1) ≤ e) :
    topWeight n r e a ≤ loss n r e * topWeight n r e (a+1) := by
  have hk : (1:ℝ) ≤ r.choose 2 := by
    exact_mod_cast (Nat.choose_pos (by omega : 2 ≤ r))
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h₁ : (a:ℝ)+1 ≤ e := by exact_mod_cast (show a+1 ≤ e by omega)
  have he : doubleLead n r a * n * r.choose 2 = doubleLead n r (a+1) * ((a:ℝ)+1) := by
    rw [doubleLead,doubleLead,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,pow_succ,pow_succ]
    have hf : (0:ℝ) < a.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    field_simp
  have hh : doubleLead n r a * n ≤ doubleLead n r (a+1) * (e:ℝ) := by
    have hn' : 0 ≤ doubleLead n r a := by unfold doubleLead; positivity
    have ha' : 0 ≤ doubleLead n r (a+1) := by unfold doubleLead; positivity
    exact (le_mul_of_one_le_right (mul_nonneg hn' hp.le) hk).trans
      (he.le.trans (mul_le_mul_of_nonneg_left h₁ ha'))
  rw [topWeight,topWeight, show e-2*a = e-2*(a+1)+2 by omega, pow_add, loss]
  apply le_of_mul_le_mul_right _ hp
  rw [mul_right_comm (_ / _) _ (n:ℝ),div_mul_cancel₀ _ hp.ne']
  convert mul_le_mul_of_nonneg_right hh
    (show 0 ≤ (2 * (e:ℝ) * r)^(e-2*(a+1)) * (2 * (e:ℝ) * r)^2 by positivity) using 1 <;> ring

theorem block_sum (hr : 3 ≤ r) (hn : 0 < n) (hz : loss n r e ≤ 1/2) (ha : 2*a ≤ e) :
    ∑ j ∈ range (a+1), block n r e j ≤ 2 * topWeight n r e a := by
  induction a with
  | zero =>
    rw [sum_range_one]
    linarith only [block_bound n r e 0, topWeight_nonneg n r e 0]
  | succ a ih =>
    rw [sum_range_succ]
    have h := (topWeight_step hr hn ha).trans
      (mul_le_mul_of_nonneg_right hz (topWeight_nonneg n r e (a+1)))
    linarith only [ih (by omega), h, block_bound n r e (a+1)]

theorem row_eq (n r e : ℕ) :
    rowMass n r e = ∑ j ∈ range (e/2+1), block n r e j := by
  simp only [block,layer,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨h,hh⟩ := mem_eligibleSets.mp hs
  have ha : (occupiedRows s).card ≤ e/2 := by
    by_cases hd : DoubleRows s
    · have := hd.card_eq
      omega
    · have := hh.card_lt hd
      omega
  simp [mem_range_succ_iff.mpr ha]

theorem even_block (h : e = 2*a) :
    block n r e a = (doubleSets n r e).card := by
  have he : layer n r e a = doubleSets n r e := by
    ext s
    rw [layer,mem_filter,mem_eligibleSets,mem_doubleSets]
    constructor
    · rintro ⟨⟨he,hs⟩,ha⟩
      refine ⟨he,?_⟩
      by_contra hn
      have := hs.card_lt hn
      omega
    · rintro ⟨he,hs⟩
      have := hs.card_eq
      exact ⟨⟨he,hs.eligible⟩,by omega⟩
  rw [block,he]
  calc
    _ = ∑ _s ∈ doubleSets n r e, (1:ℝ) := by
      refine sum_congr rfl fun s hs => ?_
      simp [Occupancy.rowWt_double (mem_doubleSets.mp hs).2]
    _ = _ := by simp

theorem row_even (hr : 3 ≤ r) (hn : 0 < n) (hz : loss n r e ≤ 1/2) (he : e = 2*(e/2)) :
    rowMass n r e ≤ (doubleSets n r e).card + 2 * loss n r e * doubleLead n r (e/2) := by
  have hl : 0 ≤ loss n r e := by unfold loss; positivity
  rw [row_eq, sum_range_succ, even_block he, add_comm]
  refine add_le_add le_rfl ?_
  have h : topWeight n r e (e/2) = doubleLead n r (e/2) := by
    rw [topWeight,show e-2*(e/2) = 0 by omega,pow_zero,mul_one]
  generalize hx : e/2 = a at h ⊢
  cases a with
  | zero => rw [sum_range_zero]; unfold doubleLead; positivity
  | succ a =>
    have hh := topWeight_step (a := a) (e := e) hr hn (by omega)
    rw [h] at hh
    linarith only [block_sum (a := a) hr hn hz (by omega), hh]

theorem row_odd (hr : 3 ≤ r) (hn : 0 < n) (hz : loss n r e ≤ 1/2) (he : e = 2*(e/2)+1) :
    rowMass n r e ≤ 2 * (doubleLead n r (e/2) * (2 * (e:ℝ) * r)) := by
  rw [row_eq]
  have h := block_sum (a := e/2) hr hn hz (by omega)
  rw [topWeight,show e-2*(e/2) = 1 by omega,pow_one] at h
  exact h

end Virial.RandomMatching.Excess
