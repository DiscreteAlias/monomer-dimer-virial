import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Error propagation for the disks in checks/disks.py and checks/contours.py.
All bounds refer to real units after division by Q. -/
namespace Virial.Disks

/-- Two componentwise errors of size at most u cost at most 2u in disk radius. -/
theorem component_rounding {x y : ℂ} {u : ℝ}
    (hx : |x.re - y.re| ≤ u) (hy : |x.im - y.im| ≤ u) :
    ‖x-y‖ ≤ 2*u := by
  have h := Complex.norm_le_abs_re_add_abs_im (x-y)
  rw [Complex.sub_re, Complex.sub_im] at h
  linarith

/-- The radius formula for a product with a rounded center.
The upper bound A already includes the radius of the first disk. -/
theorem product {z w a b t : ℂ} {A B r s u : ℝ}
    (hz : ‖z-a‖ ≤ r) (hw : ‖w-b‖ ≤ s)
    (ha : ‖a‖ + r ≤ A) (hb : ‖b‖ ≤ B)
    (hx : |(a*b).re - t.re| ≤ u) (hy : |(a*b).im - t.im| ≤ u) :
    ‖z*w-t‖ ≤ A*s + B*r + 2*u := by
  have hza : ‖z‖ ≤ A := by
    calc
      _ = ‖a + (z-a)‖ := by congr 1; ring
      _ ≤ ‖a‖ + ‖z-a‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have left : ‖z*(w-b)‖ ≤ A*s := by
    rw [norm_mul]
    exact mul_le_mul hza hw (norm_nonneg _) ((norm_nonneg z).trans hza)
  have right : ‖b*(z-a)‖ ≤ B*r := by
    rw [norm_mul]
    exact mul_le_mul hb hz (norm_nonneg _) ((norm_nonneg b).trans hb)
  rw [show z*w-t = z*(w-b) + b*(z-a) + (a*b-t) by ring]
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add left right)) (component_rounding hx hy))

/-- A disk accepted by the contour test keeps every image point inside the
density disk and at least the requested clearance from the target. -/
theorem accepted {z c p : ℂ} {r cutoff clearance : ℝ}
    (h : ‖z-c‖ ≤ r) (hinside : ‖c‖ + r < cutoff)
    (houtside : r + clearance < ‖c-p‖) :
    ‖z‖ < cutoff ∧ clearance < ‖z-p‖ := by
  have h₁ := norm_add_le (z-c) c
  rw [sub_add_cancel] at h₁
  have h₂ := norm_add_le (c-z) (z-p)
  rw [sub_add_sub_cancel, norm_sub_rev c z] at h₂
  constructor <;> linarith

end Virial.Disks
