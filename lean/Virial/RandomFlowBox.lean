import Virial.RandomPoissonInventory

/-!
# Bounds for sums of products over finite count events

Enlarge a finite set of count vectors to the Cartesian product of its
coordinate projections. This needs only bounds on finite partial sums
of the absolute one-dimensional kernels.
-/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Stein.Flow

variable {k : ℕ}

theorem box_bound (S : Finset (Counts (Fin k))) (f : Fin k → ℕ → ℝ)
    (b : Fin k → ℝ) (h : ∀ l (s : Finset ℕ), ∑ z ∈ s, |f l z| ≤ b l) :
    |∑ y ∈ S, ∏ l, f l (y l)| ≤ ∏ l, b l := by
  let B := fun l : Fin k => S.image (fun y => y l)
  let U := Fintype.piFinset (δ := fun _ : Fin k => ℕ) B
  have hS : S ⊆ U := by
    intro y hy
    exact Fintype.mem_piFinset.mpr (fun l => mem_image_of_mem _ hy)
  calc
    _ ≤ ∑ y ∈ S, |∏ l, f l (y l)| := abs_sum_le_sum_abs _ _
    _ = ∑ y ∈ S, ∏ l, |f l (y l)| := by
      refine sum_congr rfl fun _ _ => ?_
      rw [abs_prod]
    _ ≤ ∑ y ∈ U, ∏ l, |f l (y l)| := sum_le_sum_of_subset_of_nonneg hS
      (fun _ _ _ => prod_nonneg (fun _ _ => abs_nonneg _))
    _ = ∏ l, ∑ z ∈ B l, |f l z| :=
      (prod_univ_sum (κ := fun _ : Fin k => ℕ) B (fun l z => |f l z|)).symm
    _ ≤ _ := prod_le_prod (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))
      (fun l _ => h l (B l))

private theorem exceptional_product (i : Fin k) (b : ℝ) :
    (∏ l : Fin k, if l = i then b else 1) = b := by
  rw [← mul_prod_erase _ _ (mem_univ i), if_pos rfl]
  have h : (∏ l ∈ univ.erase i, if l = i then b else 1) = 1 :=
    prod_eq_one fun l hl => if_neg (mem_erase.mp hl).1
  rw [h, mul_one]

theorem box_one (S : Finset (Counts (Fin k))) (f : Fin k → ℕ → ℝ) (i : Fin k)
    {A : ℝ} (hi : ∀ s : Finset ℕ, ∑ z ∈ s, |f i z| ≤ A)
    (h : ∀ l, l ≠ i → ∀ s : Finset ℕ, ∑ z ∈ s, |f l z| ≤ 1) :
    |∑ y ∈ S, ∏ l, f l (y l)| ≤ A := by
  refine (box_bound S f (fun l => if l = i then A else 1) ?_).trans_eq (exceptional_product i A)
  intro l s
  by_cases he : l = i
  · subst l
    simpa only [if_pos rfl] using hi s
  · simpa only [if_neg he] using h l he s

theorem box_two (S : Finset (Counts (Fin k))) (f : Fin k → ℕ → ℝ)
    (i j : Fin k) (hij : i ≠ j) {A B : ℝ}
    (hi : ∀ s : Finset ℕ, ∑ z ∈ s, |f i z| ≤ A)
    (hj : ∀ s : Finset ℕ, ∑ z ∈ s, |f j z| ≤ B)
    (h : ∀ l, l ≠ i → l ≠ j → ∀ s : Finset ℕ, ∑ z ∈ s, |f l z| ≤ 1) :
    |∑ y ∈ S, ∏ l, f l (y l)| ≤ A * B := by
  let b := fun l : Fin k => (if l = i then A else 1) * (if l = j then B else 1)
  have hb : (∏ l, b l) = A * B := by
    unfold b
    rw [prod_mul_distrib, exceptional_product, exceptional_product]
  refine (box_bound S f b ?_).trans_eq hb
  intro l s
  by_cases h₁ : l = i
  · subst l
    simpa only [b,if_pos rfl,if_neg hij,mul_one] using hi s
  by_cases h₂ : l = j
  · subst l
    simpa only [b,if_pos rfl,if_neg hij.symm,one_mul] using hj s
  simpa only [b,if_neg h₁,if_neg h₂,one_mul] using h l h₁ h₂ s

end Virial.RandomMatching.Stein.Flow
