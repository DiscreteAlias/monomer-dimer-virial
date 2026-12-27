import Virial.DirectionCover
import Virial.ImageAccess
import Virial.PhysicalSigns

/-! The access segment starts at the top of the circle. Once the
strict comparison is proved for g itself, the analytic theorem can
take T = g on the circle and E = 0. The earlier disk estimates have
already accounted for both sources of error in the comparison. -/
noncomputable section
namespace Virial.Grid
open Spectral MeasureTheory
open scoped ComplexConjugate

theorem radius_pos : 0 < val circleRadius := val_pos (by decide)

theorem Comparison.join (d : Comparison) :
    (roundCurve d.x d.y 4).start.center ∈ Metric.closedBall d.origin.center (val circleRadius) := by
  have he : (roundCurve d.x d.y 4).start.center - d.origin.center =
      (val circleRadius : ℂ) * Complex.I := by
    apply Complex.ext <;>
      norm_num [roundCurve, origin, micro, Point.center, circleRadius, val, Q]
    ring
  rw [Metric.mem_closedBall, dist_eq_norm, he, norm_mul, Complex.norm_I,
    mul_one, Complex.norm_of_nonneg radius_pos.le]

theorem Comparison.signs {X : Type*} [DecidableEq X] {G : SimpleGraph X} [G.LocallyFinite]
    {n : ℕ} {r : X} {A : TreeSpace X →L[ℂ] TreeSpace X} {μ : Measure ℝ}
    {m a : ℕ → ℝ} {ρ : ℝ} {d : Comparison} {e : Test}
    (law : RootLaw G r n A μ) (ex : PhysicalSeries A μ (4*n) (n+1) m a)
    (hc : d.Boundary e (g A))
    (ha : FiniteAccess (roundCurve d.x d.y 4) (g A) ρ)
    (he : val e.cutoff = ρ) (hρ : ρ ≤ 1)
    (hx : 0 ≤ d.origin.center.re - val circleRadius)
    (hy : val circleRadius < d.origin.center.im)
    (hL : 4 * (n:ℝ) < 3 * (d.origin.center.re-val circleRadius)^2 -
      (d.origin.center.im+val circleRadius)^2)
    (hh : ((n:ℝ)+1) / 8^2 < ρ) : FourSigns m a ρ := by
  refine ex.four_signs_of_circle law
    (p:=e.target.center) (γ:=d.gamma) (c:=d.origin.center) (b:=val circleRadius)
    (T:=fun u => g A (d.point u)) (E:=fun _ => 0) (H:=8)
    hρ radius_pos hx hy hL ha.connected ⟨_,d.join,ha.start⟩ ha.upper ?_ ?_ ?_
    ha.bound (by norm_num) hh ha.top
  · intro u _
    simp [point]
  · intro u hu
    rw [zero_mul, sub_zero]
    exact (nn d.reserve).trans_lt (hc u hu).1
  intro u hu
  rw [add_zero, ← he]
  exact (hc u hu).2

end Virial.Grid
