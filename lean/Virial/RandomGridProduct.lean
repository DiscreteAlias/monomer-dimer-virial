import Virial.RandomOccupScale

/-!
# The fixed-order Newton product

The discrete product rule shifts the second factor. Newton expansion of
that shift yields a second finite sum. Only shift index zero survives in
the limit, giving the ordinary Cauchy product.
-/

noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching.Grid

variable {n j a b : ℕ}

theorem diff_product (f g : ℕ → ℝ) (j i : ℕ) :
    diff j (fun x => f x * g x) i =
      ∑ a ∈ range (j+1), (j.choose a : ℝ) * (diff a f i * diff (j-a) g (i+a)) := by
  induction j generalizing i with
  | zero => simp [diff]
  | succ j ih =>
    rw [diff, ih, ih, Finset.sum_choose_succ_mul
      (fun a b => diff a f i * diff b g (i+a)) j, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a ha => ?_
    have hj := mem_range_succ_iff.mp ha
    rw [show j+1-a = j-a+1 by omega, diff (j-a+1) g (i+a), diff (a+1) f i,
      show i+1+a = i+a+1 by omega, Nat.add_assoc i a 1]
    ring

def gridKernel (n j a b : ℕ) : ℝ :=
  ((n.choose j : ℝ) * j.choose a * a.choose b) /
    ((n.choose a : ℝ) * n.choose (j-a+b))

theorem coeff_product (f g : ℕ → ℝ) (hj : j ≤ n) :
    coeff n (fun x => f x * g x) j =
      ∑ a ∈ range (j+1), ∑ b ∈ range (a+1),
        gridKernel n j a b * (coeff n f a * coeff n g (j-a+b)) := by
  rw [coeff, diff_product, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have ha' := mem_range_succ_iff.mp ha
  rw [Nat.zero_add, diff_newton g a (j-a), mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hb' := mem_range_succ_iff.mp hb
  have hx : (n.choose a : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero (ha'.trans hj)
  have hy : (n.choose (j-a+b) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero (by omega : j-a+b ≤ n)
  rw [gridKernel, coeff, coeff]
  field_simp <;> ring

private theorem choose_scaled (j : ℕ) :
    Tendsto (fun n : ℕ => (n.choose j : ℝ) / (n : ℝ)^j) atTop (𝓝 (1 / (j.factorial : ℝ))) := by
  simpa using Occupancy.choose_limit (r := 1) (by decide) j

private theorem kernel_value (ha : a ≤ j) (b : ℕ) :
    ((1 / (j.factorial : ℝ)) * j.choose a * a.choose b) /
      ((1 / (a.factorial : ℝ)) * (1 / ((j-a+b).factorial : ℝ))) * (0 : ℝ)^b =
      if b = 0 then 1 else 0 := by
  by_cases hb : b = 0
  · subst b
    simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero, if_true]
    have hc : (j.choose a : ℝ) * a.factorial * (j-a).factorial = j.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha
    have hf (k : ℕ) : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hj := hf j
    have hx := hf a
    have hy := hf (j-a)
    field_simp
    <;> linarith only [hc]
  · rw [zero_pow hb, mul_zero, if_neg hb]

theorem kernel_limit (ha : a ≤ j) (b : ℕ) :
    Tendsto (fun n => gridKernel n j a b) atTop (𝓝 (if b = 0 then 1 else 0)) := by
  have hx : (0 : ℝ) < a.factorial := Nat.cast_pos.mpr (Nat.factorial_pos a)
  have hy : (0 : ℝ) < (j-a+b).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ht := (((((choose_scaled j).mul_const (j.choose a : ℝ)).mul_const (a.choose b : ℝ)).div
    ((choose_scaled a).mul (choose_scaled (j-a+b))) (by positivity)).mul
      ((Occupancy.const_div_n 1).pow b))
  rw [kernel_value ha b] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_ge_atTop (j+b)] with n hn hj
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc : (n.choose a : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero (by omega : a ≤ n)
  have hd : (n.choose (j-a+b) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero (by omega : j-a+b ≤ n)
  have he : (n : ℝ)^j = (n : ℝ)^a * (n : ℝ)^(j-a) := by
    rw [← pow_add, Nat.add_sub_of_le ha]
  rw [gridKernel, he, pow_add (n : ℝ) (j-a) b, div_pow, one_pow]
  field_simp <;> ring

end Virial.RandomMatching.Grid
