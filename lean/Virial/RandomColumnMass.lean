import Virial.RandomColumnStep

/-!
# Absolute bounds for the composed multipliers

Multiplication by z is a contraction. Apply this to the rational
identity for J after clearing its denominator. This gives a bound
uniform in the cutoff, including both endpoints of the retained series.
-/

noncomputable section
open Finset
open PowerSeries (C X)
namespace Virial.RandomMatching

variable {n r s m : ℕ}

private def colMass (m : ℕ) (f : PowerSeries ℝ) : ℝ :=
  truncMass m (fun j => PowerSeries.coeff j f)

private theorem colMass_scale (m : ℕ) (a : ℝ) (f : PowerSeries ℝ) :
    colMass m (C a * f) = |a| * colMass m f := by
  simp only [colMass, PowerSeries.coeff_C_mul, truncMass_scale]

private theorem colMass_add (m : ℕ) (f g : PowerSeries ℝ) :
    colMass m (f+g) ≤ colMass m f + colMass m g := by
  simp only [colMass, map_add]
  exact truncMass_add m _ _

private theorem colMass_sub (m : ℕ) (f g : PowerSeries ℝ) :
    colMass m (f-g) ≤ colMass m f + colMass m g := by
  unfold colMass truncMass
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [map_sub]
  exact abs_sub _ _

private theorem colMass_X (m : ℕ) (f : PowerSeries ℝ) :
    colMass m (X*f) ≤ colMass m f := by
  cases m with
  | zero => simp [colMass, truncMass]
  | succ m =>
    have hx : colMass (m+1) (X*f) = colMass m f := by
      unfold colMass truncMass
      rw [mul_comm X f, sum_range_succ']
      simp only [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        map_mul, PowerSeries.constantCoeff_X, mul_zero, abs_zero, add_zero]
    rw [hx]
    exact truncMass_mono (Nat.le_succ m) _

private theorem colMass_one (m : ℕ) : colMass m 1 = 1 := by
  unfold colMass truncMass
  rw [sum_eq_single_of_mem 0 (mem_range_succ_iff.mpr (Nat.zero_le m))]
  · simp
  · intro i _ hi
    simp [PowerSeries.coeff_one, hi, Ne.symm hi]

private theorem colMass_base (m : ℕ) : colMass m (1-X) ≤ 2 := by
  have hx := colMass_X m 1
  rw [mul_one, colMass_one] at hx
  have hb := colMass_sub m 1 X
  rw [colMass_one] at hb
  linarith only [hb, hx]

theorem columnJ_mass (hr : 3 ≤ r) (m : ℕ) : truncMass m (columnJ r) ≤ (r : ℝ)-1 := by
  change colMass m (columnJSeries r) ≤ (r : ℝ)-1
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have he : C (r : ℝ) * columnJSeries r =
      C (1-(r : ℝ)) * (1-X) - C ((r : ℝ)-1-1) * (X*columnJSeries r) := by
    simp only [map_sub, map_one]
    linear_combination columnJ_relation (show 0 < r by omega)
  have hb := colMass_sub m (C (1-(r : ℝ)) * (1-X))
    (C ((r : ℝ)-1-1) * (X*columnJSeries r))
  rw [← he] at hb
  simp only [colMass_scale, abs_of_nonneg (Nat.cast_nonneg r : 0 ≤ (r : ℝ)),
    abs_of_nonpos (show 1-(r : ℝ) ≤ 0 by linarith),
    abs_of_nonneg (show 0 ≤ (r : ℝ)-1-1 by linarith)] at hb
  have hu := hb.trans (add_le_add
    (mul_le_mul_of_nonneg_left (colMass_base m) (by linarith : 0 ≤ -(1-(r : ℝ))))
    (mul_le_mul_of_nonneg_left (colMass_X m (columnJSeries r))
      (by linarith : 0 ≤ (r : ℝ)-1-1)))
  linarith only [hu]

theorem column_multiplier_bound (hr : 3 ≤ r) (m : ℕ) :
    truncMass m (columnH r) + truncMass m (columnJ r) ≤ 2 * (r : ℝ) := by
  change colMass m (columnHSeries r) + colMass m (columnJSeries r) ≤ 2 * (r : ℝ)
  rw [columnHSeries]
  have hj : colMass m (columnJSeries r) ≤ (r : ℝ)-1 := columnJ_mass hr m
  have hh := colMass_add m (1-X) (X*columnJSeries r)
  linarith only [hh, hj, colMass_X m (columnJSeries r), colMass_base m]

/-- The uniform estimate for the recovered columns depends only on
the initial column, the degree, the cutoff and the size of the graph. -/
theorem composedColumn_perturbation {D : ℕ → ℝ} {ε : ℝ}
    (hr : 3 ≤ r) (hn : 0 < n) (hm : 2*m ≤ n)
    (hsmall : 8 * (r : ℝ) * (m : ℝ)^2 ≤ n)
    (hbase : truncMass m (fun j => composedColumn n r 0 j - D j) ≤ ε) (hs : s ≤ m) :
    truncMass (m-s) (fun j => composedColumn n r s j - D j) ≤
      ε + 8 * (r : ℝ) * (m : ℝ)^2 / n * truncMass m (composedColumn n r 0) := by
  have h8 : 4 * (2 * (r : ℝ)) * (m : ℝ)^2 = 8 * (r : ℝ) * (m : ℝ)^2 := by ring
  have h := column_perturbation hn hm (column_multiplier_bound hr m)
    (by rw [h8]; exact hsmall) (composedColumn_step hr (by omega)) hbase hs
  rw [h8] at h
  exact h

end Virial.RandomMatching
