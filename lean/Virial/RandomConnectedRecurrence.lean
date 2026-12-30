import Virial.RandomConnectedIncidence

/-!
# An energy for the alternating vertex recurrence at the exact exponent
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

variable {G : Layout} {s : Bool} {S b : ℝ} {x y : V → ℝ}

def Bound (G : Layout) (S : ℝ) :=
  ∀ s x, (∑ i, x i) = 0 → size (cross G s x) ≤ S * size x

def quadratic (G : Layout) (S : ℝ) (s : Bool) (x y : V → ℝ) :=
  S * (size x + 2 * size y) - 8 * ip y (cross G s x)

theorem lower (h : Bound G S) (hy : ∑ i, y i = 0) (x : V → ℝ) (s : Bool) :
    (S-8)*size x ≤ quadratic G S s x y := by
  have hc := h (!s) y hy
  have he : 0 ≤ size (cross G (!s) y) - 4 * ip x (cross G (!s) y) + 4 * size x := by
    simp only [size,ip,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_nonneg fun i _ => by nlinarith only [sq_nonneg (cross G (!s) y i - 2*x i)]
  rw [quadratic,transpose]
  linarith only [hc,he]

theorem upper (h : Bound G S) (hx : ∑ i, x i = 0) (y : V → ℝ) (s : Bool) :
    quadratic G S s x y ≤ 5*S*size x + (2*S+4)*size y := by
  have he : 0 ≤ size (cross G s x) + 2 * ip y (cross G s x) + size y := by
    simp only [size,ip,mul_sum,← sum_add_distrib]
    exact sum_nonneg fun i _ => by nlinarith only [sq_nonneg (cross G s x i + y i)]
  rw [quadratic]
  linarith only [h s x hx,he]

theorem identity (hb : S*b = (b+2)^2) (G : Layout) (s : Bool) (x y : V → ℝ) :
    let z := cross G s x
    b * (b * quadratic G S s x y - quadratic G S (!s) (fun i => z i - 2*y i) x) =
      b*(b-2)*(S * size x - size z) +
        2*(b-2) * size (fun i => z i - (b+2)*y i) := by
  intro z
  rw [quadratic,quadratic,transpose G (!s),Bool.not_not]
  change b * (b * (S * (size x + 2*size y) - 8*ip y z) -
    (S * (size (fun i => z i - 2*y i) + 2 * size x) -
      8 * ip (fun i => z i - 2*y i) z)) = _
  have he (a : ℝ) : size (fun i => z i - a*y i) =
      size z - 2*a*ip y z + a^2 * size y := by
    simp only [size,ip,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hi : ip (fun i => z i - 2*y i) z = size z - 2*ip y z := by
    simp only [size,ip,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [he,he,hi]
  linear_combination (2*(b-2)*size y - size z + 4*ip y z) * hb

theorem propagate (h : Bound G S) (hb : S*b = (b+2)^2) (hb' : 2 < b)
    (hx : ∑ i, x i = 0) (y : V → ℝ) (s : Bool) :
    quadratic G S (!s) (fun i => cross G s x i - 2*y i) x ≤ b * quadratic G S s x y := by
  have he := identity hb G s x y
  have h0 : 0 < b := by linarith
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ h0
  dsimp only at he
  rw [he]
  have hc : 0 < b-2 := by linarith
  exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (h s x hx)))
    (mul_nonneg (by positivity) (size_nn _))

end Window
end Virial.RandomMatching.Connected
