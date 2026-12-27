import Virial.RandomAddition

/-! Sum the addition formula over any finite list of n-sets. -/
noncomputable section
open Finset
namespace Virial.RandomMatching

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] {n q j : ℕ}

def overlapTotal (S : β → Finset α) (p : Equiv.Perm α) (f : ℕ → ℝ) :=
  ∑ x, ∑ y, f (hit (S x) (S y) p)

private theorem expand_square (f : β → β → ℝ) :
    (∑ x, ∑ y, f x y)^2 = ∑ x, ∑ u, ∑ y, ∑ v, f x y * f u v := by
  rw [sq, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun y _ => mul_sum _ _ _

private theorem overlap_square (S : β → Finset α) (f : ℕ → ℝ) :
    ∑ p, (overlapTotal S p f)^2 = ∑ x, ∑ u, ∑ y, ∑ v, covar (S x) (S u) (S y) (S v) f f := by
  unfold overlapTotal covar
  simp_rw [expand_square]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_comm

theorem overlap_covariance (hq : 2 ≤ q) (hj : j ≤ n) (hN : Fintype.card α = (q+1)*n)
    (S : β → Finset α) (hs : ∀ x, (S x).card = n) :
    zonal n q j n * (∑ p, (overlapTotal S p (zonal n q j))^2) =
      (Fintype.card (Equiv.Perm α):ℝ) * (overlapTotal S (Equiv.refl _) (zonal n q j))^2 := by
  rw [overlap_square]
  simp only [overlapTotal, hit, show ((Equiv.refl α).symm : α → α) = id from rfl, image_id]
  rw [sq, sum_mul]
  simp_rw [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun v _ => ?_
  rw [zonal_addition hq hj hN (hs x) (hs u) (hs y) (hs v)]
  ring

omit [Fintype α] in
theorem coord_overlap (hq : 2 ≤ q) (hj : j ≤ n) (S : β → Finset α)
    (p : Equiv.Perm α) (d : ℝ) :
    coord n q (fun i => overlapTotal S p (fun t => kernel ((q+1)*n) n t i) * d) j =
    overlapTotal S p (zonal n q j) * d := by
  rw [coord_times hq hj]
  unfold overlapTotal
  rw [coord_sum hq hj (fun x i => ∑ y, kernel ((q+1)*n) n (hit (S x) (S y) p) i)]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  exact coord_sum hq hj (fun y => kernel ((q+1)*n) n (hit (S x) (S y) p))

end Virial.RandomMatching
