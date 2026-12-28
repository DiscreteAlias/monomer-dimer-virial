import Virial.RandomRecoverStep

/-!
# Coefficientwise limits of the recovery columns
-/

noncomputable section
open Filter Topology Finset
open PowerSeries (C X)
namespace Virial.RandomMatching

def RecoverLimit (f : ℕ → PowerSeries ℝ) (g : PowerSeries ℝ) : Prop :=
  ∀ k, Tendsto (fun n => PowerSeries.coeff k (f n)) atTop (𝓝 (PowerSeries.coeff k g))

variable {f : ℕ → PowerSeries ℝ} {g : PowerSeries ℝ} {r : ℕ}

theorem RecoverLimit.left (h : RecoverLimit f g) (a : PowerSeries ℝ) :
    RecoverLimit (fun n => a * f n) (a * g) := by
  intro k
  simp only [PowerSeries.coeff_mul]
  exact tendsto_finset_sum _ fun p _ => (h p.2).const_mul _

theorem RecoverLimit.deriv (h : RecoverLimit f g) :
    RecoverLimit (fun n => PowerSeries.derivative ℝ (f n)) (PowerSeries.derivative ℝ g) := by
  intro k
  simp only [PowerSeries.coeff_derivative]
  exact (h (k+1)).mul_const _

theorem RecoverLimit.euler (h : RecoverLimit f g) (r : ℕ) :
    RecoverLimit (fun n => recoverD r (f n)) (recoverD r g) :=
  h.deriv.left _

theorem recoverColumn_limit (hr : 3 ≤ r) (h : RecoverLimit (fun n => recoverMean n r) g)
    (s : ℕ) : RecoverLimit (fun n => recoverColumn n r s) (recoverP r ^ s * g) := by
  induction s with
  | zero => simpa only [recoverColumn_zero, pow_zero, one_mul] using h
  | succ s ih =>
    intro k
    have hd : Tendsto (fun n : ℕ => (n : ℝ) - s) atTop atTop := by
      refine tendsto_atTop.mpr fun b => ?_
      have hc : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      filter_upwards [hc.eventually (eventually_ge_atTop (b + s))] with n hn
      exact (le_sub_iff_add_le.mpr hn)
    have ht := ((ih.euler r k).add (((ih.left (recoverP r - 1)) k).const_mul (s : ℝ))).div_atTop hd
    have ht' := (ih.left (recoverP r) k).add ht
    rw [add_zero, ← mul_assoc, ← pow_succ'] at ht'
    refine ht'.congr' ?_
    filter_upwards [eventually_gt_atTop s] with n hn
    exact (recoverT_step hr hn k).symm

theorem recoverColumn_error (hr : 3 ≤ r) (h : RecoverLimit (fun n => recoverMean n r) g)
    (s k : ℕ) :
    Tendsto (fun n => PowerSeries.coeff k
      (recoverColumn n r s - recoverP r ^ s * recoverMean n r)) atTop (𝓝 0) := by
  have ht := (recoverColumn_limit hr h s k).sub (h.left (recoverP r ^ s) k)
  simpa only [map_sub, sub_self] using ht

theorem recover_limit_diag (hg : PowerSeries.constantCoeff g = 1) (r s : ℕ) :
    PowerSeries.coeff s (recoverP r ^ s * g) = (r : ℝ)^s := by
  have hp : recoverP r = X * (C (r : ℝ) * (1+X)⁻¹) := by rw [recoverP]; ring
  rw [hp, mul_pow, mul_assoc, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [PowerSeries.constantCoeff_inv, hg]

theorem recoverT_self_limit (hr : 3 ≤ r) (h : RecoverLimit (fun n => recoverMean n r) g)
    (hg : PowerSeries.constantCoeff g = 1) (s : ℕ) :
    Tendsto (fun n => recoverT n r s s) atTop (𝓝 ((r : ℝ)^s)) := by
  rw [← recover_limit_diag hg]
  exact recoverColumn_limit hr h s s

end Virial.RandomMatching
