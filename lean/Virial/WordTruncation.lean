import Virial.ReturnPrefix
import Virial.ReturnFork

/-!
# A direct finite-depth alternative for bounding the word sums

The total next-turn mass is exactly the prefix ratio. A geometric
remainder therefore works at any depth, without a return-count table.
The half-walk tail can give a substantially tighter estimate.
-/

noncomputable section
namespace Virial.FirstReturn
open Crystal

theorem Safe.add {d e : Disk} (h : Safe d) (k : Safe e) : Safe (d+e) :=
  (norm_add_le _ _).trans (add_le_add h k)

theorem Safe.nat {d : Disk} (h : Safe d) (n : ℕ) : Safe (n • d) := by
  induction n with
  | zero => rw [zero_smul]; exact safe_zero
  | succ n ih => rw [succ_nsmul]; exact ih.add h

theorem turns_safe (v : ℕ → ℂ) (m j a b : ℕ) :
    Safe (turns v m j a b).1 ∧ Safe (turns v m j a b).2 := by
  induction m generalizing j a b with
  | zero => exact ⟨safe_zero,safe_zero⟩
  | succ m ih =>
    obtain ⟨ho,hs⟩ := ih (j+1) b (a-1)
    have h : Safe 1 := by change ‖(1:ℂ)‖ ≤ 1; simp
    rw [turns]
    exact ⟨(h.add (hs.nat (a-1))).scale_left _, (ho.nat a).scale_left _⟩

variable {X : Type*} [DecidableEq X] {n : ℕ} {M : Model} {w : Wiring X n}
  {a : Disk → ℝ}

theorem phase_le_mass (M : Model) (i j : Color n) :
    phase (turn (M.turns n) i j) ≤ mass (turn (M.turns n) i j) := by
  have hh : Safe (block n M.v).1 ∧ Safe (block n M.v).2 := turns_safe M.v _ _ _ _
  unfold turn
  split
  · exact hh.2.scale_left M.h
  · exact hh.1.scale_left M.h

theorem row_mass (M : Model) (i : Color n) :
    ∑ j ∈ Finset.univ.erase i, mass (turn (M.turns n) i j) = M.ratio n := by
  have h := congrArg Prod.snd (gather_ratio M i 1)
  simpa only [gather, mass, Prod.snd_sum, Prod.snd_mul, rad, mul_one] using h

structure Row (M : Model) (n : ℕ) (a : Disk → ℝ) : Prop where
  gauge : Gauge (n:=n) (M.turns n) a
  bound : ∀ i : Color n, (∑ j ∈ Finset.univ.erase i, a (turn (M.turns n) i j)) ≤ M.ratio n

theorem phase_row (M : Model) (n : ℕ) : Row M n phase :=
  ⟨gauge_phase _, fun i => (Finset.sum_le_sum (fun j _ => phase_le_mass M i j)).trans_eq
    (row_mass M i)⟩

theorem mass_row (M : Model) (n : ℕ) : Row M n mass :=
  ⟨gauge_mass (weight_nonneg n M.h M.v), fun i => (row_mass M i).le⟩

theorem Row.extend (ha : Row M n a) (i : Color n) (d e : Color n → ℝ)
    {b : ℝ} (hb : 0 ≤ b) (he : ∀ j, d j ≤ e j + b) :
    (∑ j ∈ Finset.univ.erase i, a (turn (M.turns n) i j) * d j) ≤
      (∑ j ∈ Finset.univ.erase i, a (turn (M.turns n) i j) * e j) + M.ratio n * b := by
  refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (he j)
    (ha.gauge.nn i j)).trans ?_
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (ha.bound i) hb)

theorem Row.total (ha : Row M n a) (hr : M.ratio n < 1) (w : Wiring X n)
    (x : Port X n) (m : ℕ) (y : Port X n) :
    words w (M.turns n) a x m y ≤ 1/(1-M.ratio n) := by
  have hp := sub_pos.mpr hr
  induction m generalizing y with
  | zero => rw [words]; positivity
  | succ m ih =>
    rw [words]
    have hh : 1 + M.ratio n * (1/(1-M.ratio n)) = 1/(1-M.ratio n) := by
      field_simp
      ring
    refine le_trans ?_ hh.le
    apply add_le_add (by split <;> simp)
    simpa only [mul_zero, Finset.sum_const_zero, zero_add] using
      ha.extend (label (w.mate y))
        (fun j => words w (M.turns n) a x m (site (ctr (w.mate y)) j))
        (fun _ => 0) (b:=1/(1-M.ratio n)) (by positivity)
        (fun j => by rw [zero_add]; exact ih _)

theorem Row.truncate (ha : Row M n a) (hr : M.ratio n < 1) (w : Wiring X n)
    (x : Port X n) (k m : ℕ) (y : Port X n) :
    words w (M.turns n) a x m y ≤ words w (M.turns n) a x k y +
      (M.ratio n)^k * (1/(1-M.ratio n)) := by
  have hp := sub_pos.mpr hr
  have hn := ratio_nn M n
  induction k generalizing m y with
  | zero => simpa [words] using ha.total hr w x m y
  | succ k ih =>
    cases m with
    | zero =>
      rw [words]
      exact add_nonneg (words_nn ha.gauge _ _ _ _) (by positivity)
    | succ m =>
      rw [words, words, add_assoc, pow_succ', mul_assoc (M.ratio n)]
      apply add_le_add le_rfl
      exact ha.extend _ _ _ (by positivity) (fun j => ih m (site (ctr (w.mate y)) j))

theorem Row.finite_test (ha : Row M n a) (hr : M.ratio n < 1) (k : ℕ) {W : ℝ}
    (hw : ∀ x : Port X n, words w (M.turns n) a x k x +
      (M.ratio n)^k * (1/(1-M.ratio n)) ≤ W) : WordBound M w a W :=
  fun x m => (ha.truncate hr w x k m x).trans (hw x)

end Virial.FirstReturn
