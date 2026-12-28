import Virial.RandomCoupledPrefix
import Virial.RandomColumnMass
import Virial.RandomExcessControl
import Virial.RandomCutoff

/-! Uniform coefficient transport on the full logarithmic prefix. -/
noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching
open Excess

variable {n m r : ℕ}

def meanConstant (r : ℕ) : ℝ := 2 * (48 * (r:ℝ)^2 + 2)
def columnConstant (r : ℕ) : ℝ := meanConstant r + 24 * (r:ℝ)
def prefixRate (n m : ℕ) : ℝ := (m:ℝ)^4 / n

structure SmallCut (n r m : ℕ) : Prop where
  size : 0 < n
  start : 1 ≤ m
  half : 2*m ≤ n
  column : 8 * (r:ℝ) * (m:ℝ)^2 ≤ n
  collision : (m:ℝ)^2 / n ≤ 1/2
  layer : loss n r m ≤ 1/2
  error : columnConstant r * prefixRate n m ≤ 1/4

theorem smallCut_eventually (r : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, SmallCut n r (logCut c n) := by
  have ht (a : ℝ) (d : ℕ) : Tendsto
      (fun n => a * (logCut c n : ℝ)^d / n) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_div_assoc] using (logCut_pow_div hc d).const_mul a
  filter_upwards [eventually_gt_atTop (0:ℕ), (logCut_grows hc).eventually (eventually_ge_atTop 1),
    (ht 2 1).eventually (gt_mem_nhds zero_lt_one),
    (ht (8*r) 2).eventually (gt_mem_nhds zero_lt_one),
    (logCut_pow_div hc 2).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    (ht (4*(r:ℝ)^2) 3).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    (ht (columnConstant r) 4).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))]
    with n hn hm h₁ h₂ h₃ h₄ h₅
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [pow_one,div_lt_one hp] at h₁
  rw [div_lt_one hp] at h₂
  rw [mul_div_assoc] at h₅
  exact ⟨hn,hm,by exact_mod_cast h₁.le,h₂.le,h₃.le,h₄.le,h₅.le⟩

theorem composed_mean_bound (hr : 3 ≤ r) (m : ℕ) :
    truncMass m (psVector (composedMean r)) ≤ (m:ℝ)+1 := by
  have hp : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hq : 0 < (r:ℝ)-1 := by linarith
  refine (pull_mass hr m (PowerSeries.mk (occSeries r))).trans ?_
  calc
    _ ≤ ∑ _j ∈ range (m+1), (1:ℝ) := by
      refine sum_le_sum fun j _ => ?_
      rw [PowerSeries.coeff_mk, abs_of_nonneg (occSeries_nonneg hr j)]
      exact (div_le_one (pow_pos hq _)).mpr (occSeries_le hr j)
    _ = _ := by simp

theorem composed_inverse_bound (hr : 3 ≤ r) (m : ℕ) :
    truncMass m (psVector (composedMean r)⁻¹) ≤ 2 := by
  rw [pull_inverse hr]
  exact (pull_mass hr m _).trans (occ_inverse_mass hr m)

theorem mean_bias (hr : 3 ≤ r) (h : SmallCut n r m) :
    truncMass m (fun j => composedColumn n r 0 j - psVector (composedMean r) j) ≤
      meanConstant r * prefixRate n m := by
  have hp : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hq : 0 < (r:ℝ)-1 := by linarith
  have hm : (1:ℝ) ≤ m := by exact_mod_cast h.start
  have hmn := h.half
  have ht := pull_mass hr m (recoverMean n r - PowerSeries.mk (occSeries r))
  unfold truncMass psVector at ht
  simp only [map_sub,PowerSeries.coeff_mk] at ht
  simp only [truncMass,psVector,composedColumn_zero,composedMean]
  refine ht.trans ?_
  calc
    _ ≤ ∑ _j ∈ range (m+1), (48*(r:ℝ)^2+2) * ((m:ℝ)^3/n) := by
      refine sum_le_sum fun j hj => ?_
      have hjm := mem_range_succ_iff.mp hj
      have h₁ : (j:ℝ)^2/n ≤ (m:ℝ)^2/n := by gcongr
      have h₂ : loss n r j ≤ loss n r m := by unfold loss; gcongr
      have hb := (finite_excess hr h.size (by omega : j ≤ n)
        (h₁.trans h.collision) (h₂.trans h.layer)).2
      rw [div_le_iff₀ (pow_pos hq j)]
      refine hb.trans (mul_le_mul_of_nonneg_right ?_ (pow_pos hq j).le)
      have h₃ : (m:ℝ)^2/n ≤ (m:ℝ)^3/n :=
        div_le_div_of_nonneg_right (pow_le_pow_right₀ hm (by decide : 2 ≤ 3)) (by positivity)
      refine (add_le_add (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 12))
        (mul_le_mul_of_nonneg_left (h₁.trans h₃) (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
      unfold loss
      ring
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add_one]
      refine (mul_le_mul_of_nonneg_right (by linarith : (m:ℝ)+1 ≤ 2*m) (by positivity)).trans_eq ?_
      unfold meanConstant prefixRate
      ring

theorem uniform_column_error (hr : 3 ≤ r) (h : SmallCut n r m) :
    ColumnError n r m (columnConstant r * prefixRate n m) := by
  have hb := mean_bias hr h
  have hm : (1:ℝ) ≤ m := by exact_mod_cast h.start
  have hmc : meanConstant r * prefixRate n m ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 24*r))
      (by unfold prefixRate; positivity : 0 ≤ prefixRate n m)).trans h.error
  have h₀ : truncMass m (composedColumn n r 0) ≤ 3 * (m:ℝ) := by
    have hh := truncMass_add m (fun j => composedColumn n r 0 j - psVector (composedMean r) j)
      (psVector (composedMean r))
    simp only [sub_add_cancel] at hh
    linarith only [hh,hb,hmc,composed_mean_bound hr m,hm]
  intro s hs
  refine (composedColumn_perturbation hr h.size h.half h.column hb hs).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₀ (by positivity))).trans ?_
  rw [columnConstant,add_mul]
  apply add_le_add le_rfl
  have hh : (m:ℝ)^3 ≤ (m:ℝ)^4 := pow_le_pow_right₀ hm (by decide)
  unfold prefixRate
  calc
    _ = 24 * (r:ℝ) * ((m:ℝ)^3/n) := by ring
    _ ≤ _ := by gcongr

end Virial.RandomMatching
