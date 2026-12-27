import Virial.CostShift
import Virial.TrialResidual

/-! Soundness of the integer local costs. The complex part is bounded
only after summing all four groups of squares. -/
namespace Virial.Grid
open FirstReturn

def Cost.covers (u : Cost) (d : Disk) : Prop :=
  ‖d.1‖ ≤ val u.c ∧ d.2 ≤ val u.v

theorem Cost.covers.size_le {u : Cost} {d : Disk} (h : u.covers d) :
    FirstReturn.size d ≤ val u.size := by
  rw [Cost.size, add_val]
  exact add_le_add h.1 h.2

structure Data (z h : Box) (t : Trial) (M : Model) : Prop where
  good : 0 < margin z
  param : z.has M.z
  bridge : h.has M.h
  alpha : t.a.has M.α
  beta : t.b.has M.β

variable {z h : Box} {M : Model} {t : Trial}

theorem Data.pay (d : Data z h t M) {u : ℝ} {U : ℕ} (hu : 0 ≤ u) (hb : u ≤ val U) :
    u / (2*M.z.im) ≤ val (mul z.invHi U) := by
  rw [div_eq_inv_mul, ← one_div]
  exact (mul_le_mul (d.param.reciprocal d.good).2 hb hu (nn _)).trans (mul_bound _ _)

theorem Data.absent_ok (d : Data z h t M) : (absent z h).covers (missing M.z M.h) := by
  have hc := (d.bridge.plus ((d.param.shift d.good).product d.bridge.squared)).bound
  simp only [Cost.covers, absent, missing, atom, one_mul]
  rw [show Complex.I*M.h^2 / (2*(M.z.im:ℂ)) =
    Complex.I / (2*(M.z.im:ℂ)) * M.h^2 by ring]
  exact ⟨hc, d.pay (sq_nonneg _) d.bridge.sq⟩

private theorem group_bound {k T : ℕ} {p r w b : ℂ} {P R W B : Box}
    (hp : P.has p) (hr : R.has r) (hw : W.has w) (hb : B.has b) :
    ‖p‖^2 + ‖r‖^2 + k*‖w‖^2 + k*T*‖b‖^2 ≤
      val (P.norm2 + R.norm2 + k*W.norm2 + k*T*B.norm2) := by
  rw [add_val, add_val, add_val, multiple_val k, multiple_val (k*T), Nat.cast_mul]
  exact add_le_add (add_le_add (add_le_add hp.sq hr.sq)
    (mul_le_mul_of_nonneg_left hw.sq (by positivity)))
    (mul_le_mul_of_nonneg_left hb.sq (by positivity))

theorem Data.local_ok (d : Data z h t M) (k T : ℕ) :
    (localCost z h t k T).covers (present M.z M.h M.α M.β k T) := by
  have hp := d.bridge.minus d.alpha
  have hr := ((d.param.product d.alpha).minus has_one).minus (d.beta.times k)
  have hw := (d.param.product d.beta).minus d.alpha
  have hb := (hp.plus (d.alpha.product hr)).plus ((d.beta.product hw).times k)
  have hs := ((hp.squared.plus hr.squared).plus (hw.squared.times k)).plus
    (d.beta.squared.times (k*T))
  rw [Nat.cast_mul] at hs
  have hc := (hb.plus ((d.param.shift d.good).product hs)).bound
  have hv := group_bound (k:=k) (T:=T) hp hr hw d.beta
  rw [present_eq]
  dsimp only [Cost.covers]
  constructor
  · refine le_trans (le_of_eq ?_) hc
    congr 1
    ring
  exact d.pay (by positivity) hv

end Virial.Grid
