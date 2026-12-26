import Virial.SpectralPressure
import Virial.ResolventColumn

/-!
# Thermodynamic density and complex pressure in a common coordinate
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Virial.Spectral

variable {X : Type*} [DecidableEq X]

def g (A : TreeSpace X →L[ℂ] TreeSpace X) (z : ℂ) :=
  1 - z * green A (root X) z

theorem kernel_point (μ : Measure ℝ) (B : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ y in Icc 0 B, Pressure.kernel (point t) y ∂μ) = (rho μ B t : ℂ) := by
  rw [rho, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with y
  simp only [Pressure.kernel, point, div_pow, Complex.I_sq, ← Complex.ofReal_pow,
    Real.sq_sqrt ht.le, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_mul]
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [← mul_div_mul_right (y : ℂ) ((y : ℂ) - -1 / (t : ℂ)) ht']
  rw [sub_mul, div_mul_cancel₀ _ ht']
  congr 1 <;> ring

variable {A : TreeSpace X →L[ℂ] TreeSpace X} {μ : Measure ℝ} {B : ℝ}

/-- The density transform on the upper half-plane. -/
def Represents (A : TreeSpace X →L[ℂ] TreeSpace X) (μ : Measure ℝ) (B : ℝ) : Prop :=
  ∀ z : ℂ, 0 < z.im → g A z = ∫ y in Icc 0 B, Pressure.kernel z y ∂μ

theorem Represents.positive (h : Represents A μ B) {t : ℝ} (ht : 0 < t) :
    g A (point t) = (rho μ B t : ℂ) :=
  (h _ (point_upper ht)).trans (kernel_point μ B ht)

variable [IsProbabilityMeasure μ]

theorem Represents.derivative (h : Represents A μ B) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (V μ B) (-g A z / z) z := by
  rw [h _ hz]
  exact V_deriv μ B hz

theorem Represents.analytic (h : Represents A μ B) :
    AnalyticOnNhd ℂ (g A) {z : ℂ | 0 < z.im} := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  intro z hz
  have han : AnalyticAt ℂ (fun w => -w * deriv (V μ B) w) z :=
    analyticAt_id.neg.mul ((V_analytic μ B).deriv z hz)
  apply han.congr
  filter_upwards [ho.mem_nhds hz] with w hw
  have hn : w ≠ 0 := fun e => by simp [e] at hw
  rw [(h.derivative hw).deriv]
  field_simp

end Virial.Spectral
