import Virial.RandomNoiseResidual
import Virial.RandomNoiseGrowth

/-! An entrywise error of order z/n stays summable across the chosen logarithmic window. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {r n d m k : ℕ} {A U z a : ℝ} {u v : Stub n r → Fin d}
  {D : EdgeSet n r} {p : Pairing n r}

def amplification (d r : ℕ) (A : ℝ) :=
  ((d:ℝ)+1) * (2*((d:ℝ)+1)*r*Stable.loss d r A)

theorem amp_nonneg (d r : ℕ) (ha : 0 ≤ A) : 0 ≤ amplification d r A := by
  unfold amplification Stable.loss Stable.coeff
  positivity

theorem trace_error (b : Budget n r m A U) (hd : ((d:ℝ)+1)*r ≤ A)
    (l : Stable u (Equiv.refl _) D a A z) (h : Stable v p.symm D a A z)
    (hk : k ≤ m) :
    |((table (markLabel v p.symm D) * table (markLabel u (Equiv.refl _) D))^k).trace -
      ((ideal v a * ideal u a)^k).trace| ≤ amplification d r A * U^2 * z/n := by
  have ha := l.big.le
  have hu := b.pos
  have hz := zero_le_one.trans l.unit
  have hr : 1 ≤ (r:ℝ) := Nat.one_le_cast.mpr (by have := h.deg; omega)
  have he : 0 ≤ Stable.loss d r A := by unfold Stable.loss Stable.coeff; positivity
  have ht := h.close.trace_pair l.close hr (by positivity) (by simp) k
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at ht
  have hb : ((d:ℝ)+1)*r ≤ base r A := by
    have hw : 1 ≤ (2:ℝ)^r := one_le_pow₀ (by norm_num)
    have hh := le_mul_of_one_le_left ha (one_le_mul_of_one_le_of_one_le hw hw)
    unfold base
    linarith
  have hp : ((((d:ℝ)+1)*r)^2)^k ≤ U := by
    rw [← pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hb _).trans
      ((pow_le_pow_right₀ (one_base r ha) (by omega : 2*k ≤ 4*m)).trans b.grow)
  have hl := b.size_le k (by omega)
  refine ht.trans ?_
  calc
    _ ≤ ((d:ℝ)+1) * (U * U * (2*((d:ℝ)+1)*r*(Stable.loss d r A * z / n))) := by
        gcongr
    _ = _ := by unfold amplification; ring

def allowance (d r : ℕ) (A : ℝ) (n : ℕ) := (6 + amplification d r A)/root8 n

theorem allowance_zero (d r : ℕ) (A : ℝ) : Tendsto (allowance d r A) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop root_top

theorem sum_cost (b : Budget n r m A U) (ha : 0 ≤ A) (hg : U^7 ≤ root8 n) :
    2*U^7/n + (m:ℝ)*(2*U^6/n + 2*U^6/n + amplification d r A * U^2 * tolerance n/n)
      ≤ allowance d r A n := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr b.hn
  have hu := b.pos
  have ho := (one_le_pow₀ b.one (n := 7)).trans hg
  have hx := zero_lt_one.trans_le ho
  have hm := b.size_le m (by omega)
  have ht := amp_nonneg d r ha
  have hz : 0 ≤ tolerance n := by unfold tolerance; positivity
  have hy := (pow_le_pow_right₀ b.one (by decide : 3 ≤ 7)).trans hg
  calc
    _ ≤ 2*U^7/n + U*(2*U^6/n + 2*U^6/n + amplification d r A * U^2 * tolerance n/n) := by gcongr
    _ = (6*U^7 + amplification d r A * U^3 * tolerance n)/n := by ring
    _ ≤ (6*root8 n + amplification d r A * root8 n * tolerance n)/n := by gcongr
    _ ≤ (6*root8 n*tolerance n + amplification d r A * root8 n * tolerance n)/n := by
        exact div_le_div_of_nonneg_right
          (add_le_add (le_mul_of_one_le_right (by positivity)
            (show 1 ≤ tolerance n from one_le_pow₀ ho)) le_rfl) hn.le
    _ = _ := by
      rw [allowance,tolerance,← root_eight n]
      field_simp
      <;> ring

end Virial.RandomMatching.Inverse.Noise
