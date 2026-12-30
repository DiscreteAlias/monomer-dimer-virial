import Virial.RandomConnectedTreeMoment
import Virial.RandomConnectedPorts
import Virial.RandomNoiseTotals

/-!
# The centered terminal class kernel for a masked cubic pairing

Use the class closing weight also off the parity support, as a
nonnegative extension. An unused class contributes zero throughout.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

namespace Route
variable {X : Type} [Fintype X]

variable {n d : ℕ} (B : Mask n d)

def pivotMass (n : ℕ) : ℝ := ((n:ℝ)*3)⁻¹

def feature (i : Fin d) (x : Port n) :=
  (if shade B x = i then (1:ℝ) else 0) - Noise.pop B.right i * pivotMass n

def weights (i : Fin d) := (Noise.pop B.right i)⁻¹

def score (x y : Port n) :=
  if shade B x = shade B y then weights B (shade B x) else 0

theorem shade_positive (x : Port n) : 0 < Noise.pop B.right (shade B x) := by
  rcases x with ⟨_|_,x⟩
  · change 0 < Noise.pop B.right (B.left x)
    rw [← B.typed]
    exact Noise.pop_pos _ _
  · exact Noise.pop_pos B.right x

theorem weights_nn (i : Fin d) : 0 ≤ weights B i := by
  unfold weights Noise.pop
  positivity

theorem close_le (x y : Port n) : close (draw B) x y ≤ score B x y := by
  rcases x with ⟨_|_,s⟩ <;> rcases y with ⟨_|_,t⟩
  · have h : close (draw B) (false,s) (false,t) = 0 := by
      simp [close,draw,Noise.uniform,pool]
    rw [h,score]; split <;> first | exact weights_nn _ _ | exact le_rfl
  · unfold close
    rw [price_lr]
    by_cases he : B.left s = B.right t <;> simp [Noise.edge,score,shade,weights,he]
  · unfold close
    rw [price_rl]
    simp [Noise.edge,score,shade,weights,eq_comm]
  · have h : close (draw B) (true,s) (true,t) = 0 := by
      simp [close,draw,Noise.uniform,pool]
    rw [h,score]; split <;> first | exact weights_nn _ _ | exact le_rfl

theorem center_score (hn : 0 < n) :
    (fun x y => score B x y - pivotMass n) = contrast (feature B) (weights B) := by
  funext x y
  let P := Noise.pop B.right
  let e := fun (x : Port n) i => if shade B x = i then (1:ℝ) else 0
  let c := pivotMass n
  have h (i : Fin d) : feature B i x * feature B i y * weights B i =
      (if shade B x = i then e y i * weights B i else 0) -
      e x i*c - e y i*c + P i * c^2 := by
    have he (z : Port n) : e z i * P i * weights B i = e z i := by
      by_cases hh : shade B z = i
      · subst i
        rw [mul_assoc]
        unfold P weights
        rw [mul_inv_cancel₀ (shade_positive B z).ne',mul_one]
      simp [e,hh]
    have hp : P i * P i * weights B i = P i := by
      change P i * P i * (P i)⁻¹ = P i
      by_cases h0 : P i = 0
      · simp [h0]
      rw [mul_assoc,mul_inv_cancel₀ h0,mul_one]
    have hh : (if shade B x = i then e y i * weights B i else 0) =
        e x i * e y i * weights B i := by unfold e; split_ifs <;> ring
    rw [hh]
    change (e x i - P i*c)*(e y i - P i*c)*weights B i = _
    linarith only [congrArg (fun z => z*c) (he x),congrArg (fun z => z*c) (he y),
      congrArg (fun z => z*c^2) hp]
  have hs (z : Port n) : ∑ i, e z i = 1 := by simp [e]
  have ht : (∑ i, P i)*c^2 = c := by
    rw [show ∑ i, P i = (n:ℝ)*3 by simpa using Noise.total_pop B.right]
    unfold c pivotMass
    field_simp
  rw [contrast,sum_congr rfl (fun i _ => h i),sum_add_distrib,sum_sub_distrib,
    sum_sub_distrib,← sum_mul,← sum_mul,← sum_mul,hs,hs,ht]
  have hz : (∑ i, if shade B x = i then e y i * weights B i else 0) = score B x y := by
    simp [e,score,ite_mul,eq_comm]
  rw [hz]
  unfold c
  ring

end Route
end Virial.RandomMatching.Connected
