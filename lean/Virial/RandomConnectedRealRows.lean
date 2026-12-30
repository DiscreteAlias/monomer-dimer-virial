import Virial.RandomNoiseResidual
import Virial.RandomNoiseFlat
import Virial.RandomConnectedFibreTable

/-!
# One-step perturbations under a fixed-size deletion mask
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

variable {n : ℕ} {u v : Stub n 3 → E} {s h : Bool}
  {p σ : Pairing n 3} {z : ℝ} {D : EdgeSet n 3}

def tolerance (n : ℕ) (z : ℝ) := 4000000*z/n

theorem positive : 0 ≤ retention := by norm_num [retention]
theorem unit : retention ≤ 1 := by norm_num [retention]

theorem allowance (hf : Fibres u (witness h) s) (hn : 0 < n)
    (hz : 1 ≤ z) (ht : 200*z ≤ n) : Noise.Margin u retention 200 z := by
  refine ⟨positive,unit,by norm_num,hn,by decide,hz,ht,by norm_num [retention],?_⟩
  intro i _
  rw [hf.uniform,retention]
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem proportions (hf : Fibres u (witness h) s)
    (hs : Noise.Stable u σ D retention 200 z) (i : Label) :
    |Noise.pop (Noise.markLabel u σ D) i * pivotMass n - pi0 i| ≤ tolerance n z := by
  let m := Noise.markLabel u σ D
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hs.base
  have hz := hs.unit
  have he : |Noise.pop m i - pi0 i * ((n:ℝ)*3)| ≤ z := by
    refine Fin.cases ?_ (fun e => ?_) i
    · rw [pi_values.1]
      simpa only [Nat.cast_ofNat] using hs.error
    rw [pi_values.2,show retention / 66 * ((n:ℝ)*3) = retention * Noise.pop u e by
      rw [hf.uniform]; ring]
    exact hs.singles e
  change |Noise.pop m i * pivotMass n - pi0 i| ≤ _
  rw [pivotMass,← div_eq_mul_inv,div_sub' (by positivity : (n:ℝ)*3 ≠ 0),abs_div,
    abs_of_pos (by positivity : (0:ℝ) < n*3),tolerance,div_le_div_iff₀ (by positivity) hp]
  rw [mul_comm (pi0 i)] at he
  nlinarith only [mul_le_mul_of_nonneg_right he hp.le,mul_pos (by linarith : 0 < z) hp]

theorem ratios (hf : Fibres u (witness h) s)
    (hs : Noise.Stable u σ D retention 200 z) (i j : Label) :
    |Noise.table (Noise.markLabel u σ D) i j / 2 - idealStep (witness h) s (atom j) i| ≤
      tolerance n z := by
  have hx := hs.close.diff i j
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hs.base
  have hz : 0 ≤ z := le_trans zero_le_one hs.unit
  rw [← hf.ideal hs.base,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (div_le_div_of_nonneg_right hx (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [tolerance,div_right_comm]
  apply div_le_div_of_nonneg_right _ hp.le
  norm_num [Noise.Stable.loss,Noise.Stable.coeff]
  linarith

def masked (hp : ∀ i, v (p i) = u i) (D : EdgeSet n 3) : Mask n 67 :=
  ⟨Noise.markLabel u (Equiv.refl _) D,Noise.markLabel v p.symm D,p,Noise.marked_right hp D⟩

end Window
end Virial.RandomMatching.Connected
