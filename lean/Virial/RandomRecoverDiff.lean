import Virial.RandomRecover

/-!
# The Euler operator in the loop variable

Differentiating each finite column supplies a recurrence with coefficients
bounded at every fixed order.
-/

noncomputable section
open Finset
open PowerSeries (C X derivative)
namespace Virial.RandomMatching

variable {n r s : ℕ}

def recoverD (r : ℕ) (f : PowerSeries ℝ) : PowerSeries ℝ :=
  X * (1 - C ((r : ℝ) - 1) * X) * (1 + C ((r : ℝ) - 1) * X)⁻¹ * derivative ℝ f

theorem recoverD_mul (r : ℕ) (f g : PowerSeries ℝ) :
    recoverD r (f * g) = f * recoverD r g + g * recoverD r f := by
  simp only [recoverD, (derivative ℝ).leibniz, smul_eq_mul]
  ring

theorem recoverD_C (r : ℕ) (x : ℝ) : recoverD r (C x) = 0 := by
  simp [recoverD]

theorem recoverD_sum {ι : Type*} (r : ℕ) (a : Finset ι) (f : ι → PowerSeries ℝ) :
    recoverD r (∑ i ∈ a, f i) = ∑ i ∈ a, recoverD r (f i) := by
  simp only [recoverD, map_sum, mul_sum]

private theorem recoverD_eigen_mul {f g a b : PowerSeries ℝ}
    (hf : recoverD r f = a * f) (hg : recoverD r g = b * g) :
    recoverD r (f * g) = (a + b) * (f * g) := by
  rw [recoverD_mul, hf, hg]
  ring

private theorem recoverD_eigen_pow {f a : PowerSeries ℝ}
    (hf : recoverD r f = a * f) (m : ℕ) :
    recoverD r (f ^ m) = (m * a) * f ^ m := by
  induction m with
  | zero => simp [recoverD]
  | succ m ih =>
    rw [pow_succ, recoverD_eigen_mul ih hf, Nat.cast_succ]
    ring

private theorem recoverD_eigen_inv {f a : PowerSeries ℝ}
    (hf : recoverD r f = a * f) (hu : PowerSeries.constantCoeff f ≠ 0) :
    recoverD r f⁻¹ = (-a) * f⁻¹ := by
  have h := recoverD_mul r f⁻¹ f
  rw [PowerSeries.inv_mul_cancel f hu, hf, show recoverD r 1 = 0 by simp [recoverD]] at h
  apply mul_left_cancel₀ (show f ≠ 0 by intro e; simp [e] at hu)
  linear_combination -h

private theorem recoverD_minus (r : ℕ) :
    recoverD r (1 - C ((r : ℝ) - 1) * X) =
      -(C ((r : ℝ) - 1) * X * (1 + C ((r : ℝ) - 1) * X)⁻¹) *
        (1 - C ((r : ℝ) - 1) * X) := by
  rw [recoverD, map_sub (derivative ℝ), (derivative ℝ).leibniz, PowerSeries.derivative_C,
    PowerSeries.derivative_X, (derivative ℝ).map_one_eq_zero]
  simp only [smul_eq_mul]
  ring

private theorem recoverD_plus (r : ℕ) :
    recoverD r (1 + X) =
      (X * (1 - C ((r : ℝ) - 1) * X) * (1 + C ((r : ℝ) - 1) * X)⁻¹ * (1 + X)⁻¹) *
        (1 + X) := by
  rw [mul_assoc _ ((1 + X : PowerSeries ℝ)⁻¹) (1 + X),
    PowerSeries.inv_mul_cancel _ (by simp)]
  simp [recoverD]

theorem recoverD_loopT (r : ℕ) : recoverD r (loopT r) = 1 * loopT r := by
  have hx : recoverD r X =
      ((1 - C ((r : ℝ) - 1) * X) * (1 + C ((r : ℝ) - 1) * X)⁻¹) * X := by
    rw [recoverD, PowerSeries.derivative_X]
    ring
  have hi := recoverD_eigen_inv (recoverD_minus r) (by simp)
  have hc := PowerSeries.inv_mul_cancel (1 + C ((r : ℝ) - 1) * X) (by simp)
  rw [loopT, recoverD_eigen_mul hx (recoverD_eigen_pow hi 2)]
  congr 1
  push_cast
  linear_combination hc

private theorem recoverD_slope (n : ℕ) (hr : 3 ≤ r) :
    ((2*n : ℕ) : PowerSeries ℝ) * (-(C ((r : ℝ) - 1) * X * (1 + C ((r : ℝ) - 1) * X)⁻¹)) +
      (((r-2)*n : ℕ) : PowerSeries ℝ) *
        (X * (1 - C ((r : ℝ) - 1) * X) * (1 + C ((r : ℝ) - 1) * X)⁻¹ * (1 + X)⁻¹) =
       -((n : PowerSeries ℝ) * recoverP r) := by
  have hg := PowerSeries.inv_mul_cancel (1 + C ((r : ℝ) - 1) * X) (by simp)
  have hh := PowerSeries.inv_mul_cancel (1 + X : PowerSeries ℝ) (by simp)
  rw [recoverP, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ r)]
  simp only [map_sub, map_natCast, map_one, Nat.cast_ofNat] at hg ⊢
  linear_combination
    2 * (n : PowerSeries ℝ) * ((r : PowerSeries ℝ) - 1) * X *
      (1 + ((r : PowerSeries ℝ) - 1) * X)⁻¹ * hh
    - (n : PowerSeries ℝ) * (r : PowerSeries ℝ) * X * (1 + X)⁻¹ * hg

theorem recoverD_loopA (n : ℕ) (hr : 3 ≤ r) :
    recoverD r (loopA n r) = -((n : PowerSeries ℝ) * recoverP r) * loopA n r := by
  rw [loopA, recoverD_eigen_mul (recoverD_eigen_pow (recoverD_minus r) (2*n))
    (recoverD_eigen_pow (recoverD_plus r) ((r-2)*n)), recoverD_slope n hr]

theorem recoverD_term (n i : ℕ) (hr : 3 ≤ r) :
    recoverD r (loopA n r * loopT r ^ i) =
      ((i : PowerSeries ℝ) - (n : PowerSeries ℝ) * recoverP r) * (loopA n r * loopT r ^ i) := by
  rw [recoverD_eigen_mul (recoverD_loopA n hr) (recoverD_eigen_pow (recoverD_loopT r) i)]
  ring

end Virial.RandomMatching
