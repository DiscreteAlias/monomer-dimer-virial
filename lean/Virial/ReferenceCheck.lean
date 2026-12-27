import Virial.ReferenceSystem
import Virial.GridProposal

/-! A single integer certificate works simultaneously for every
parameter in a closed disk. The proposals need not come from iteration. -/
namespace Virial.Grid
open FirstReturn

structure Sample where
  domain : Box
  values : List Point

def Sample.point (s : Sample) (j : ℕ) : Point := s.values[j]?.getD ⟨0,0⟩
def Sample.box (s : Sample) (j : ℕ) := inflate s.domain (s.point j)
def childSum (l : List Point) := l.foldr Point.plus ⟨0,0⟩

theorem center_sum (l : List Point) : (childSum l).center = (l.map Point.center).sum := by
  induction l with
  | nil => apply Complex.ext <;> simp [childSum, Point.center]
  | cons p l ih =>
    change (p.plus (childSum l)).center = _
    rw [Point.center_plus, ih, List.map_cons, List.sum_cons]

def Sample.test (s : Sample) (n : ℕ) (i : Species n) : Bool :=
  accepts (s.point i.val) (childSum ((family n i).map (fun j => s.point j.val))) s.domain.p

def Sample.valid (s : Sample) (n : ℕ) : Bool :=
  decide (0 < margin s.domain) && (List.finRange (2*n+1)).all (s.test n)

structure Inside (s : Sample) (n : ℕ) (M : Model) : Prop where
  root : (s.box 0).has M.G
  bridge : (s.box 1).has M.h
  internal : ∀ j, 0 < j → j < 2*n → (s.box (j+1)).has (M.v j)

theorem Sample.solve {s : Sample} {n : ℕ} (hn : 0 < n) (ok : s.valid n = true)
    {z : ℂ} (hz : s.domain.has z) (trial : Model) :
    ∃ M : Model, M.z = z ∧ M.α = trial.α ∧ M.β = trial.β ∧ M.split = trial.split ∧
      0 < M.z.im ∧ Reference M n ∧ Inside s n M := by
  rw [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  have hm := margin_pos ok.1
  have hp := Forward.im_pos (nn eps) hm hz
  let v := fun i : Species n => (s.point i.val).center
  have hc (i : Species n) : s.test n i = true := ok.2 i (by simp)
  have hy (i : Species n) : (s.point i.val).y < 0 :=
    (of_decide_eq_true (hc i)).1
  have hl : Forward.Lower v := fun i => negative (hy i)
  have hd (i : Species n) : ‖Forward.input (family n) v i - s.domain.p.center‖ ≤ val eps := by
    have h := residual_ok (hc i)
    rw [center_sum, List.map_map] at h
    exact h
  obtain ⟨x,hx,ex,hb⟩ := Forward.enclose (family n) hl (nn eps) hm hd hz
  have hu (j : ℕ) (hj : j ≤ 2*n) : (s.box j).has (x (idx n j)) := by
    have hh := (hb (idx n j)).trans (radius_bound ok.1 (hy (idx n j)))
    simp only [v, idx_val hj] at hh
    exact hh
  exact ⟨build n z x trial, rfl, rfl, rfl, rfl, hp, reference hn hp hx ex trial,
    hu 0 (by omega), hu 1 (by omega), fun j _ hj => hu (j+1) (by omega)⟩

end Virial.Grid
