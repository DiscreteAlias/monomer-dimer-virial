import Virial.RectangleWinding

/-! The index of an interior linear factor and the two-turn slit test.
All switches take place strictly above or below the real axis. -/
noncomputable section
namespace Virial.Rect
open Set Complex

theorem linear {z : ℂ} (hz : z ∈ inside) : Winds (fun w => w-z) 1 := by
  change (2218/1000 < z.re ∧ z.re < 2392/1000) ∧ 116/1000 < z.im ∧ z.im < 210/1000 at hz
  have hc (j : ℕ) (a b : ℝ) :
      ContinuousOn ((fun w => w-z) ∘ edge j) (Icc a b) :=
    ((continuous_edge j).sub continuous_const).continuousOn
  have hl (t : ℝ) : -(edge 0 t-z) ∈ slitPlane := by
    left
    rw [neg_re, sub_re, west]
    exact neg_pos.mpr (sub_neg.mpr hz.1.1)
  have hb (t : ℝ) : (edge 1 t-z).im < 0 := by
    rw [sub_im,south]
    exact sub_neg.mpr hz.2.1
  have hr (t : ℝ) : edge 2 t-z ∈ slitPlane := by
    left
    rw [sub_re,east]
    exact sub_pos.mpr hz.1.2
  have ht (t : ℝ) : 0 < (edge 3 t-z).im := by
    rw [sub_im,north]
    exact sub_pos.mpr hz.2.2
  refine ⟨_,_,_,_,_,_,
    Change.left (hc 0 0 1) (fun t _ => hl t),
    Change.right (hc 1 0 (1/2)) (fun t _ => Or.inr (hb t).ne),
    Change.right (hc 1 (1/2) 1) (fun t _ => Or.inr (hb t).ne),
    Change.right (hc 2 0 (1/2)) (fun t _ => hr t),
    Change.right (hc 2 (1/2) 1) (fun t _ => hr t),
    Change.left (hc 3 0 1) (fun t _ => Or.inr (neg_ne_zero.mpr (ht t).ne')),?_⟩
  simp only [Function.comp_apply, nw, sw, se, ne_corner, Nat.cast_one]
  rw [arg_neg_eq_arg_add_pi_of_im_neg (hb 0),arg_neg_eq_arg_sub_pi_of_im_pos (ht 0)]
  ring

/-- Six closed pieces, two branches, four changes of branch. -/
structure TwoTurns (f : ℂ → ℂ) : Prop where
  west : ∀ t ∈ Icc (0:ℝ) 1, f (edge 0 t) ∈ slitPlane
  southLeft : ∀ t ∈ Icc (0:ℝ) (1/2), -f (edge 1 t) ∈ slitPlane
  southRight : ∀ t ∈ Icc (1/2:ℝ) 1, f (edge 1 t) ∈ slitPlane
  eastLow : ∀ t ∈ Icc (0:ℝ) (1/2), f (edge 2 t) ∈ slitPlane
  eastHigh : ∀ t ∈ Icc (1/2:ℝ) 1, -f (edge 2 t) ∈ slitPlane
  north : ∀ t ∈ Icc (0:ℝ) 1, -f (edge 3 t) ∈ slitPlane
  atSW : 0 < (f (edge 1 0)).im
  atS : (f (edge 1 (1/2))).im < 0
  atE : 0 < (f (edge 2 (1/2))).im
  atNW : (f (edge 0 0)).im < 0

theorem TwoTurns.winds {f : ℂ → ℂ} (h : TwoTurns f) (hf : ContinuousOn f box) : Winds f 2 := by
  have hc (j : ℕ) (hj : j < 4) (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) :
      ContinuousOn (f ∘ edge j) (Icc a b) :=
    hf.comp (continuous_edge j).continuousOn (fun _ ht => edge_in hj ⟨ha.trans ht.1,ht.2.trans hb⟩)
  refine ⟨_,_,_,_,_,_,
    Change.right (hc 0 (by decide) 0 1 le_rfl le_rfl) h.west,
    Change.left (hc 1 (by decide) 0 (1/2) le_rfl (by norm_num)) h.southLeft,
    Change.right (hc 1 (by decide) (1/2) 1 (by norm_num) le_rfl) h.southRight,
    Change.right (hc 2 (by decide) 0 (1/2) le_rfl (by norm_num)) h.eastLow,
    Change.left (hc 2 (by decide) (1/2) 1 (by norm_num) le_rfl) h.eastHigh,
    Change.left (hc 3 (by decide) 0 1 le_rfl le_rfl) h.north,?_⟩
  simp only [Function.comp_apply, nw, sw, se, ne_corner]
  rw [arg_neg_eq_arg_sub_pi_of_im_pos h.atSW, arg_neg_eq_arg_add_pi_of_im_neg h.atS,
    arg_neg_eq_arg_sub_pi_of_im_pos h.atE, arg_neg_eq_arg_add_pi_of_im_neg h.atNW]
  push_cast
  ring

end Virial.Rect
