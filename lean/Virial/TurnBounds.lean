import Virial.TurnGrid

/-! Turn inputs and the geometric prefix factor use exactly the
order of the upward roundings in checks/error.py. -/
namespace Virial.Grid
open FirstReturn Certificate.Fixed

structure Controlled (n : ℕ) (M : Model) (r : Rates) : Prop where
  pathMass : M.Z n ≤ val r.Z
  factor : M.ratio n ≤ val r.A
  subcritical : M.ratio n < 1
  prefactor : M.prefactor n ≤ val r.P
  opposite : mass (M.turns n).1 ≤ val r.O
  same : mass (M.turns n).2 ≤ val r.S
  oddPhase : phase (M.turns n).1 ≤ val r.U
  evenPhase : phase (M.turns n).2 ≤ val r.V

private theorem per_exit {k a H : ℕ} {x y : ℝ} (hk : 0 < k)
    (hx : 0 ≤ x) (hH : x ≤ val H) (hy : k*y ≤ val a) :
    x*y ≤ val (up (mul H a) k) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  apply (mul_le_mul_iff_right₀ hk').mp
  have hc : mul H a ≤ up (mul H a) k * k := (up_least _ _ _ hk).mp le_rfl
  calc
    _ = x * (k*y) := by ring
    _ ≤ x * val a := mul_le_mul_of_nonneg_left hy hx
    _ ≤ val H * val a := mul_le_mul_of_nonneg_right hH (nn _)
    _ ≤ val (mul H a) := mul_bound _ _
    _ ≤ val (k * up (mul H a) k) := by
      rw [Nat.mul_comm]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hc) scale_pos.le
    _ = _ := multiple_val _ _

private theorem divide_bin {b : Bin} {k H : ℕ} {h : ℂ} {d : Disk} (hk : 0 < k)
    (hb : b.covers ((k:Disk)*d)) (hh : ‖h‖^2 ≤ val H) :
    mass (scale h d) ≤ val (up (mul H b.mass) k) ∧
    phase (scale h d) ≤ val (up (mul H b.phase.upper) k) := by
  constructor
  · exact per_exit hk (sq_nonneg _) hh (by simpa using hb.2)
  rw [phase, scale, norm_mul, norm_pow]
  exact per_exit hk (sq_nonneg _) hh (by simpa [norm_mul] using hb.1.bound)

private theorem prefix_bound {M : Model} {n z a : ℕ} (hz : M.Z n ≤ val z)
    (ha : M.ratio n ≤ val a) (h : a < Q) :
    M.ratio n < 1 ∧ M.prefactor n ≤ val (ratio (Q+z) (Q-a)) := by
  have he : val a < 1 := (div_lt_one scale_pos).mpr (by exact_mod_cast h)
  have hd : val (Q-a) = 1 - val a := by
    unfold val
    rw [Nat.cast_sub h.le, sub_div, div_self scale_pos.ne']
  refine ⟨ha.trans_lt he, ?_⟩
  refine le_trans ?_ (ratio_bound (Q+z) (Q-a) (by omega))
  rw [Model.prefactor, add_val, val_Q, hd]
  exact div_le_div₀ (by linarith [nn z]) (add_le_add le_rfl hz)
    (sub_pos.mpr he) (sub_le_sub_left ha _)

theorem Inside.controls {s : Sample} {n : ℕ} {M : Model} (hi : Inside s n M)
    (hn : n = 3 ∨ n = 4) (hr : (s.rates n).A < Q) :
    Controlled n M (s.rates n) := by
  obtain ⟨ho,hs⟩ := hi.bins hn
  have hh := hi.bridge.sq
  have hm := divide_bin (show 0 < n by omega) ho hh
  have hp := divide_bin (show 0 < n-1 by omega) hs hh
  have hz : M.Z n ≤ val (s.rates n).Z := by
    change M.Z n ≤ val ((s.bins n).1.mass + (s.bins n).2.mass)
    rw [Model.Z, add_val]
    exact add_le_add (by simpa using ho.2) (by simpa using hs.2)
  have ha : M.ratio n ≤ val (s.rates n).A :=
    (mul_le_mul hh hz (Z_nn _ _) (nn _)).trans (mul_bound _ _)
  obtain ⟨hc,hp'⟩ := prefix_bound hz ha hr
  exact ⟨hz,ha,hc,hp',hm.1,hp.1,hm.2,hp.2⟩

def Sample.check (s : Sample) (n : ℕ) (sharp : Bool) : Bool :=
  let r := s.rates n
  s.valid n && decide (r.A < Q) && decide ((2*n-1)*max r.O r.S < Q) &&
    (!sharp || decide ((2*n-1)*max r.U r.V < Q))

theorem Sample.certify {s : Sample} {n : ℕ} (hn : n = 3 ∨ n = 4) (trial : Model)
    (ok : s.check n trial.split = true) {z : ℂ} (hz : s.domain.has z) :
    ∃ M : Model, M.z = z ∧ M.α = trial.α ∧ M.β = trial.β ∧ M.split = trial.split ∧
      0 < M.z.im ∧ Reference M n ∧ Inside s n M ∧ Controlled n M (s.rates n) ∧
      (2*n-1)*max (s.rates n).O (s.rates n).S < Q ∧
      (trial.split = true → (2*n-1)*max (s.rates n).U (s.rates n).V < Q) := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hv,ha⟩,ho⟩,hu⟩ := ok
  obtain ⟨M,hz',hx,hy,hs,hp,hr,hi⟩ := solve (by omega) hv hz trial
  exact ⟨M,hz',hx,hy,hs,hp,hr,hi,hi.controls hn ha,ho,fun h =>
    hu.resolve_left (by simp [h])⟩

end Virial.Grid
