import Virial.ImageGrid
import Virial.CostShift
import Virial.ReferenceWords

/-! Propagate the local costs and the scalar return bounds with the
same upward multiplication order as checks/error.py. -/
namespace Virial.Grid
open FirstReturn

variable {x y : ℝ} {a b : ℕ} {s : Sample} {n : ℕ} {M trial : Model} {z : ℂ}

theorem mul_up (hx : x ≤ val a) (hy : y ≤ val b) (hn : 0 ≤ y) :
    x*y ≤ val (mul a b) :=
  (mul_le_mul hx hy hn (nn _)).trans (mul_bound _ _)

theorem times_val (hx : x ≤ val a) (b : ℕ) :
    x*val b ≤ val (mul a b) := mul_up hx le_rfl (nn _)

theorem val_trunc (a b : ℕ) : val a - val b ≤ val (a-b) := by
  rcases le_total b a with h|h
  · rw [val, val, val, Nat.cast_sub h, sub_div]
  exact (sub_nonpos.mpr (div_le_div_of_nonneg_right (by exact_mod_cast h) scale_pos.le)).trans (nn _)

theorem prefactor_up (h : AtPoint n s z trial M) :
    M.prefactor n - 1 ≤ val ((s.rates n).P - Q) := by
  refine le_trans ?_ (val_trunc _ _)
  rw [val_Q]
  exact sub_le_sub h.turn_rates.prefactor le_rfl

theorem sharp_up (h : AtPoint 3 s z trial M) (W W' : ℕ) :
    (val (exceptional s.domain (s.box 1)).v +
        (M.prefactor 3-1) * val (usual s.domain (s.box 1)).v) * val W +
      M.prefactor 3 * val (exceptional s.domain (s.box 1)).c * val W' ≤
      val (s.sharpSum (s.rates 3).P W W') := by
  rw [Sample.sharpSum, add_val]
  refine add_le_add (times_val ?_ _) (times_val (times_val h.turn_rates.prefactor _) _)
  rw [add_val]
  exact add_le_add le_rfl (times_val (prefactor_up h) _)

theorem coarse_up (h : AtPoint n s z trial M) (t : Trial) (access : Bool) (W : ℕ) :
    M.prefactor n * val (coarseCost s.domain (s.box 1) t n access) * val W ≤
      val (s.coarseSum t n access (s.rates n).P W) :=
  times_val (times_val h.turn_rates.prefactor _) _

theorem AtPoint.param_box (h : AtPoint n s z trial M) (hz : s.domain.has z) :
    s.domain.has M.z := h.param.symm ▸ hz

theorem AtPoint.enclose (h : AtPoint n s z trial M) (hz : s.domain.has z)
    {u : ℂ} {e : ℝ} {B : ℕ} (he : e ≤ val B)
    (hd : ‖u - (1-M.z*M.G)‖ ≤ ‖M.z‖ * ‖M.G‖^2 * e) :
    (s.image B).has u := by
  let ref := Box.one.minus (s.domain.product (s.box 0))
  have hf : ref.has (1-M.z*M.G) :=
    has_one.minus ((h.param_box hz).product h.root_and_forward.root)
  have hu := mul_up (h.param_box hz).bound h.root_and_forward.root.sq (sq_nonneg _)
  have hc := (mul_le_mul_of_nonneg_left he (show 0 ≤ ‖M.z‖ * ‖M.G‖^2 by positivity)).trans
    (times_val hu B)
  have ht := norm_add_le (u-(1-M.z*M.G)) ((1-M.z*M.G)-ref.p.center)
  rw [sub_add_sub_cancel] at ht
  refine ht.trans ((add_le_add (hd.trans hc) hf).trans_eq ?_)
  rw [add_comm]
  exact (add_val _ _).symm

end Virial.Grid
