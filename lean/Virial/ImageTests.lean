import Virial.ImageGrid
import Virial.CostShift

/-! Convert the integer tests to strict bounds for a point of an
image disk. Only a boundary piece has to avoid the winding target. -/
namespace Virial.Grid

theorem Point.separate {p q : Point} {k : ℕ} (h : (k:ℤ)^2 < (p.delta q).sq) :
    val k < ‖p.center-q.center‖ := by
  let d := p.delta q
  have hs : (k:ℝ)^2 < (d.x:ℝ)^2 + (d.y:ℝ)^2 := by
    rw [← d.sq_real]
    exact_mod_cast h
  have he : d.center = p.center-q.center := Point.center_delta_raw p q
  rw [← he]
  by_contra! hn
  apply (not_lt_of_ge (pow_le_pow_left₀ (norm_nonneg _) hn 2))
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  change (val k)^2 < (d.x/(Q:ℝ)) * (d.x/(Q:ℝ)) + (d.y/(Q:ℝ)) * (d.y/(Q:ℝ))
  rw [← pow_two, ← pow_two, div_pow, div_pow, ← add_div, val, div_pow]
  exact div_lt_div_of_pos_right hs (pow_pos scale_pos _)

def Test.safe (e : Test) (j : ℕ) (w : ℂ) : Prop :=
  ‖w‖ < val e.cutoff ∧ (j ≠ 4 → val e.gap < ‖w-e.target.center‖)

theorem Test.accepted {e : Test} {a : ℕ} {w : ℂ} (ha : e.accept a = true)
    (hw : (e.image a).has w) : e.safe (tile a).side w := by
  simp only [accept, passes, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ha
  have hc : val (e.image a).upper < val e.cutoff :=
    div_lt_div_of_pos_right (by exact_mod_cast ha.1) scale_pos
  refine ⟨hw.bound.trans_lt hc, fun h => ?_⟩
  have hd := Point.separate (ha.2.resolve_left h)
  rw [add_val] at hd
  exact (Disks.accepted hw ((e.image a).upper_ok.trans_lt hc) hd).2

theorem Test.on_path {e : Test} {n : ℕ} {C : ℕ → Curve} {l : List ℕ}
    (hc : chain n C 0 l = true) (ok : e.check l = true) {g : ℂ → ℂ}
    (bound : ∀ a ∈ l, ∀ z, (decode n a).domain.has z → (e.image a).has (g z))
    {j : ℕ} (hj : j < 5) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    e.safe j (g ((C j).atTime u)) := by
  obtain ⟨a,ha,he,hz⟩ := covers_piece hc hj hu
  have hs := Test.accepted (List.all_eq_true.mp ok a ha) (bound a ha _ hz)
  rwa [he] at hs

end Virial.Grid
