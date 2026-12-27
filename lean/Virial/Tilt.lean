import Virial.HexFiber
import Virial.HexPeriods
import Virial.HexNorm
import Virial.Periodic

/-!
# The tilted lift in dimension six

The point offsets use integer numerators with denominator 129. The
three-plane embedding already includes the last division by √2. Hence
the cost below measures twice the physical squared distance.
-/

noncomputable section

namespace Virial.Hex.Tilt

def H : Triple →+ Triple where
  toFun z := (z.1,z.2.1,0)
  map_zero' := rfl
  map_add' := by intros; simp

def V : Triple →+ Triple where
  toFun z := (0,0,z.2.2)
  map_zero' := rfl
  map_add' := by intros; simp

def r : ℝ := 2 * Real.sqrt ((16/129)^2 + 1/3) - 64/129
def P : ℝ := 256/129 + Real.sqrt (2 - (1/129)^2 - r^2)
def Y : ℝ := 32/129 + r

def body (b : Bool) (k : Phase) (i : Label) : Triple :=
  let j := i.2
  if b then
    if i.1 then -(root (j+1), 128 • root j, -(16 • root (k+j)))
    else -(128 • root j, root (j-1), 16 • root (k-1+j))
  else
    if i.1 then (root j, 128 • root j, -(16 • root (k+j)))
    else (128 • root j, root j, 16 • root (k+j))

def scale : Triple →+ Space where
  toFun z := P • embed (H z) + Y • embed (V z)
  map_zero' := by simp
  map_add' := by intros; simp [smul_add]; abel

def place (u : Site) : Space :=
  scale (center u.1 u.2.1) + (1/129 : ℝ) • embed (body u.2.1 u.1.1 u.2.2)

def shifts : Triple →+ Space := scale.comp lattice

def cost (a : ℝ) (z w : Triple) : ℝ :=
  a^2 * (energy z : ℝ) + a * ((energy (z+w) : ℝ) - energy z - energy w) / 129 +
    (energy w : ℝ) / 129^2

theorem r_bounds : 68/100 < r ∧ r < 69/100 := by
  unfold r
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ (16/129)^2 + 1/3 by norm_num)
  constructor <;> nlinarith only [h, Real.sqrt_nonneg ((16/129)^2 + 1/3)]

theorem P_sq : (P - 256/129)^2 = 2 - (1/129)^2 - r^2 := by
  unfold P
  rw [add_sub_cancel_left, Real.sq_sqrt]
  nlinarith only [r_bounds.1, r_bounds.2]

theorem P_bound : 16/5 < P := by
  have h : 256/129 ≤ P := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  nlinarith only [P_sq, h, r_bounds.1, r_bounds.2]

theorem Y_bound : 9/10 < Y := by unfold Y; linarith only [r_bounds.1]

theorem lift_eq : (3 * Y - r)^2 = 4 + r^2 := by
  unfold Y r
  linarith only [Real.sq_sqrt (show (0 : ℝ) ≤ (16/129)^2 + 1/3 by norm_num)]

end Virial.Hex.Tilt
