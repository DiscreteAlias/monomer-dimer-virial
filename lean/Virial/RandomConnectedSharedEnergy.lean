import Virial.RandomConnectedMargins
import Virial.RandomConnectedRouteRate

/-!
# From physical path-pair prices to the centered shared-tree energy
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

namespace Route
variable {X : Type} [Fintype X]

theorem follow_mono (T : X → Bool → X) (D : X → Law X) (x : X) (a : Plan X)
    {f g : X → ℝ} (h : ∀ z, f z ≤ g z) : follow T D x a f ≤ follow T D x a g := by
  induction a generalizing x with
  | nil => exact h x
  | cons i a ih =>
    obtain ⟨z,b⟩ := i
    simp only [follow]
    exact div_le_div_of_nonneg_right
      (add_le_add (ih _) (read_mono T D _ _ h)) (by norm_num)

theorem raw_mono (T : X → Bool → X) (D : X → Law X) (x y : X) (u v : ℕ)
    {f g : X → X → ℝ} (hn : ∀ i j, 0 ≤ f i j) (h : ∀ i j, f i j ≤ g i j) :
    raw T D x y u v f ≤ raw T D x y u v g := by
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  have h0 := mul_nonneg (wt_nn T D x a) (wt_nn T D y b)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h _ _) h0)
    (follow_mono T D x a fun i => follow_mono T D y b (h i))
    (follow_nn T D x a fun i => follow_nn T D y b (hn i))
    (mul_nonneg h0 ((hn _ _).trans (h _ _)))

variable {n d u v : ℕ} {A H : ℝ} {B : Mask n d}
    {F : Prescription n 3} {x y : Port n} {W : Finset (Bool × Fin n)}

def center (n u v : ℕ) := (2:ℝ)^(u+v) * pivotMass n

/-- Exact deficit relative to all single scripts, in unnormalized path units. -/
def loss (B : Mask n d) (F : Prescription n 3) (W : Finset (Bool × Fin n))
    (x y : Port n) (u v : ℕ) :=
  (2:ℝ)^(u+v) * join turn (draw B) x y u v (score B) - oneWord B F W x y u v

theorem energy_comparison (hn : 0 < n) (hH : 0 ≤ H) (hA : n*H ≤ A)
    (hu : (2:ℝ)^u ≤ n) (hv : (2:ℝ)^v ≤ n) (hm : ∀ r s, (draw B r).mass s ≤ H)
    (F : Prescription n 3) (W : Finset (Bool × Fin n)) (x y : Port n) :
    twoWords B F W x y u v - 2*center n u v*oneWord B F W x y u v + (center n u v)^2 ≤
      ((2:ℝ)^(u+v))^2 * Fork.energy (kernel turn (draw B)) (feature B) (weights B) x y u v +
      2*center n u v*loss B F W x y u v + 2^(u+v)*H*budget u v A := by
  have h0 := raw_mono turn (draw B) x y u v (fun i j => (draw B i).nonneg j) (close_le B)
  have he := center_raw turn (draw B) x y u v (score B) (pivotMass n)
  rw [center_score B hn,raw_energy] at he
  rw [he]
  have hp := pair_rate hH hA hu hv hm F W x y
  have h1 : raw turn (draw B) x y u v (close (draw B)) ≤
      raw turn (draw B) x y u v (score B) := h0
  unfold loss center
  linarith only [hp,mul_le_mul_of_nonneg_left h1 (sq_nonneg ((2:ℝ)^(u+v)))]

end Route
end Virial.RandomMatching.Connected
