import Virial.RandomGridProduct
import Virial.RandomGridClose

/-!
# Comparing grid multiplication and power-series multiplication

At every fixed order the two families of coefficients have bounded
moments, and the first absolute moment of their difference tends to zero.
The comparison survives each finite product.
-/

noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching.Grid

abbrev Values (r : ℕ) := ∀ n, Pairing n r → ℕ → ℝ
abbrev SeriesFamily (r : ℕ) := ∀ n, Pairing n r → PowerSeries ℝ

variable {r : ℕ} {f g : Values r} {F G : SeriesFamily r}

def Represents (f : Values r) (F : SeriesFamily r) : Prop :=
  ∀ j, Close (fun n p => coeff n (f n p) j) (fun n p => PowerSeries.coeff j (F n p))

theorem represents_mk (f : Values r) (h : ∀ j, Bdd (fun n p => coeff n (f n p) j)) :
    Represents f (fun n p => PowerSeries.mk (coeff n (f n p))) := by
  intro j
  simp only [PowerSeries.coeff_mk]
  exact close_refl (h j)

private theorem constant_diff (j i : ℕ) : diff (j+1) (fun _ => 1) i = 0 := by
  induction j generalizing i with
  | zero => simp [diff]
  | succ j ih => rw [diff, ih, ih, sub_self]

theorem represents_one : Represents (r := r) (fun _ _ _ => 1) (fun _ _ => 1) := by
  intro j
  cases j with
  | zero => simpa [coeff, diff] using (close_const (r := r) 1)
  | succ j => simpa [coeff, constant_diff, PowerSeries.coeff_one] using (close_const (r := r) 0)

theorem Represents.sub (hf : Represents f F) (hg : Represents g G) :
    Represents (fun n p i => f n p i - g n p i) (fun n p => F n p - G n p) := by
  intro j
  simp only [coeff, diff_sub, mul_sub, map_sub]
  exact (hf j).sub (hg j)

private theorem kernel_product (j : ℕ) (u v : PowerSeries ℝ) :
    (∑ a ∈ range (j+1), ∑ b ∈ range (a+1), (if b = 0 then (1 : ℝ) else 0) *
        (PowerSeries.coeff a u * PowerSeries.coeff (j-a+b) v)) =
      PowerSeries.coeff j (u*v) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega : 0 < a+1))]
  · simp
  · intro b _ hb
    rw [if_neg hb, zero_mul]

theorem Represents.mul (hf : Represents f F) (hg : Represents g G) :
    Represents (fun n p i => f n p i * g n p i) (fun n p => F n p * G n p) := by
  intro j
  let U (a b : ℕ) : Obs r := fun n p =>
    gridKernel n j a b * (coeff n (f n p) a * coeff n (g n p) (j-a+b))
  let V (a b : ℕ) : Obs r := fun n p =>
    (if b = 0 then (1 : ℝ) else 0) *
      (PowerSeries.coeff a (F n p) * PowerSeries.coeff (j-a+b) (G n p))
  have hterm (a : ℕ) (ha : a ∈ range (j+1)) (b : ℕ) : Close (U a b) (V a b) :=
    (close_tendsto (kernel_limit (mem_range_succ_iff.mp ha) b)).mul
      ((hf a).mul (hg (j-a+b)))
  have hs := close_sum (range (j+1))
    (fun a n p => ∑ b ∈ range (a+1), U a b n p)
    (fun a n p => ∑ b ∈ range (a+1), V a b n p)
    (fun a ha => close_sum (range (a+1)) (U a) (V a) (fun b _ => hterm a ha b))
  refine hs.congr ?_ (Eventually.of_forall (fun n p => kernel_product j (F n p) (G n p)))
  filter_upwards [eventually_ge_atTop j] with n hn
  exact fun p => (coeff_product (f n p) (g n p) hn).symm

theorem Represents.pow (hf : Represents f F) (k : ℕ) :
    Represents (fun n p i => (f n p i)^k) (fun n p => (F n p)^k) := by
  induction k with
  | zero => simp only [pow_zero]; exact represents_one
  | succ k ih => simp only [pow_succ]; exact ih.mul hf

end Virial.RandomMatching.Grid
