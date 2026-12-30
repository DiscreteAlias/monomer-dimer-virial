import Virial.RandomConnectedEnumerate

/-!
# The total overlap allowance on the logarithmic scale

Multiply the probability of a shared middle edge by the full number
of scripts before estimating it. The two matching-prefix factors then
give exactly one, covering the diagonal at every length.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

namespace Route
variable {X : Type} [Fintype X]

variable {n u v : ℕ} {H A : ℝ}

def returnFactor (u v : ℕ) (A : ℝ) := ((2*(u+v+1):ℕ):ℝ) * A

def budget (u v : ℕ) (A : ℝ) :=
  let R := returnFactor u v A
  ((u:ℝ)+v)*R*A + (1+u*R)*(1+v*R)

theorem scale_delta (u v : ℕ) (H : ℝ) :
    (2:ℝ)^(u+v) * delta u v H =
      ((u:ℝ)+v) * (2^u * hazard u v H) * (2^v * H) +
      (1 + 2^u * u * hazard u v H) * (1 + 2^v * v * hazard u v H) := by
  have h (t : ℕ) : (2:ℝ)^t * ((1/2)^t + t * hazard u v H) =
      1 + (2:ℝ)^t * t * hazard u v H := by
    rw [mul_add,← mul_pow]
    norm_num
    <;> ring
  unfold delta toll
  rw [pow_add,mul_add,← h u,← h v]
  ring

theorem rate (hH : 0 ≤ H) (hA : n*H ≤ A)
    (hu : (2:ℝ)^u ≤ n) (hv : (2:ℝ)^v ≤ n) :
    (2:ℝ)^(u+v) * delta u v H ≤ budget u v A := by
  have hA' : 0 ≤ A := (mul_nonneg (Nat.cast_nonneg _) hH).trans hA
  have hr : 0 ≤ hazard u v H := by unfold hazard; positivity
  have hR : 0 ≤ returnFactor u v A := by unfold returnFactor; positivity
  have h (t : ℕ) (ht : (2:ℝ)^t ≤ n) : 2^t * hazard u v H ≤ returnFactor u v A := by
    unfold hazard returnFactor
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right ht hH).trans hA)
      (Nat.cast_nonneg _)
  have h' (t : ℕ) (ht : (2:ℝ)^t ≤ n) :
      1 + (2:ℝ)^t * t * hazard u v H ≤ 1 + t * returnFactor u v A := by
    rw [mul_comm ((2:ℝ)^t),mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h t ht) (by positivity))
  rw [scale_delta]
  exact add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left (h u hu) (by positivity))
      ((mul_le_mul_of_nonneg_right hv hH).trans hA) (by positivity) (by positivity))
    (mul_le_mul (h' u hu) (h' v hv) (by positivity) (by positivity))

theorem pair_rate {d : ℕ} {B : Mask n d} (hH : 0 ≤ H) (hA : n*H ≤ A)
    (hu : (2:ℝ)^u ≤ n) (hv : (2:ℝ)^v ≤ n)
    (hm : ∀ r s, (draw B r).mass s ≤ H)
    (F : Prescription n 3) (W : Finset (Bool × Fin n)) (x y : Port n) :
    twoWords B F W x y u v ≤
      ((2:ℝ)^(u+v))^2 * raw turn (draw B) x y u v (close (draw B)) +
      2^(u+v) * H * budget u v A := by
  have hj : join turn (draw B) x y u v (close (draw B)) ≤ H :=
    read_le _ _ _ _ fun i => read_le _ _ _ _ (hm i)
  have ht : 0 ≤ delta u v H := by unfold delta toll hazard; positivity
  refine (enumerate hH hm F W x y u v).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ((2:ℝ)^(u+v))^2 * (H * delta u v H) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj ht) (by positivity)
    _ = (2:ℝ)^(u+v) * H * (2^(u+v) * delta u v H) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rate hH hA hu hv) (by positivity)

end Route
end Virial.RandomMatching.Connected
