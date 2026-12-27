import Virial.ParameterCurve
import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic.IntervalCases

/-! The four-dimensional example uses a counterclockwise rectangle,
starting at its upper left corner. All constants below are exact. -/
noncomputable section
namespace Virial.Rect
open Set Grid

def inside : Set ℂ := Ioo ((2218/1000):ℝ) (2392/1000) ×ℂ Ioo ((116/1000):ℝ) (210/1000)
def box : Set ℂ := Icc ((2218/1000):ℝ) (2392/1000) ×ℂ Icc ((116/1000):ℝ) (210/1000)

theorem opened : IsOpen inside := isOpen_Ioo.reProdIm isOpen_Ioo
theorem compact : IsCompact box := isCompact_Icc.reProdIm isCompact_Icc

theorem convex : Convex ℝ inside :=
  ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).inter
    ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))

theorem closed_region : closure inside = box := by
  rw [inside, Complex.closure_reProdIm, closure_Ioo (by norm_num : ((2218/1000):ℝ) ≠ (2392/1000)),
    closure_Ioo (by norm_num : ((116/1000):ℝ) ≠ (210/1000))]
  rfl

theorem convex_box : Convex ℝ box := closed_region ▸ convex.closure
theorem bounded : Bornology.IsBounded inside :=
  compact.isBounded.subset (closed_region ▸ (subset_closure (s:=inside)))

theorem upper {z : ℂ} (hz : z ∈ box) : 0 < z.im :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < (116/1000)) hz.2.1

theorem sector {z : ℂ} (hz : z ∈ inside) : 12 < 3 * z.re^2 - z.im^2 := by
  change ((2218/1000) < z.re ∧ z.re < (2392/1000)) ∧ (116/1000) < z.im ∧ z.im < (210/1000) at hz
  have hx : ((2218/1000):ℝ)^2 ≤ z.re^2 := pow_le_pow_left₀ (by norm_num) hz.1.1.le _
  have hy : z.im^2 ≤ ((210/1000):ℝ)^2 := pow_le_pow_left₀ (by linarith) hz.2.2.le _
  linarith

def edge (j : ℕ) (t : ℝ) : ℂ := (fourCurve j).atTime t

theorem west (t : ℝ) : edge 0 t = ⟨(2218/1000), (210/1000)-(94/1000)*t⟩ := by
  apply Complex.ext <;> norm_num [edge, fourCurve, Curve.atTime, micro, Point.center, Q] <;> ring

theorem south (t : ℝ) : edge 1 t = ⟨(2218/1000)+(174/1000)*t, (116/1000)⟩ := by
  apply Complex.ext <;> norm_num [edge, fourCurve, Curve.atTime, micro, Point.center, Q] <;> ring

theorem east (t : ℝ) : edge 2 t = ⟨(2392/1000), (116/1000)+(94/1000)*t⟩ := by
  apply Complex.ext <;> norm_num [edge, fourCurve, Curve.atTime, micro, Point.center, Q] <;> ring

theorem north (t : ℝ) : edge 3 t = ⟨(2392/1000)-(174/1000)*t, (210/1000)⟩ := by
  apply Complex.ext <;> norm_num [edge, fourCurve, Curve.atTime, micro, Point.center, Q] <;> ring

theorem nw : edge 3 1 = edge 0 0 := by rw [north,west]; norm_num
theorem sw : edge 0 1 = edge 1 0 := by rw [west,south]; norm_num
theorem se : edge 1 1 = edge 2 0 := by rw [south,east]; norm_num
theorem ne_corner : edge 2 1 = edge 3 0 := by rw [east,north]; norm_num

theorem continuous_edge (j : ℕ) : Continuous (edge j) := by
  have he : edge j = fun t : ℝ =>
      (fourCurve j).start.center + (fourCurve j).step.center * (t:ℂ) := by
    have hc : (fourCurve j).circular = false := by
      unfold fourCurve
      split <;> rfl
    funext t
    simp [edge,Curve.atTime,hc]
  rw [he]
  fun_prop

theorem edge_in {j : ℕ} (hj : j < 4) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    edge j t ∈ box := by
  rcases ht with ⟨ha,hb⟩
  change ((2218/1000) ≤ (edge j t).re ∧ (edge j t).re ≤ (2392/1000)) ∧
    (116/1000) ≤ (edge j t).im ∧ (edge j t).im ≤ (210/1000)
  interval_cases j <;> simp only [west,south,east,north, Complex.re_mk, Complex.im_mk] <;> constructor <;> constructor <;> linarith

theorem perimeter {z : ℂ} (hz : z ∈ box) (hn : z ∉ inside) :
    ∃ j < 4, ∃ t ∈ Icc (0:ℝ) 1, edge j t = z := by
  change ((2218/1000) ≤ z.re ∧ z.re ≤ (2392/1000)) ∧ (116/1000) ≤ z.im ∧ z.im ≤ (210/1000) at hz
  change ¬ (((2218/1000) < z.re ∧ z.re < (2392/1000)) ∧ (116/1000) < z.im ∧ z.im < (210/1000)) at hn
  rcases hz.1.1.eq_or_lt with hx|hx
  · refine ⟨0,by decide,((210/1000)-z.im)/(94/1000),⟨by linarith,by linarith⟩,?_⟩
    rw [west]
    exact Complex.ext hx (by dsimp; ring)
  rcases hz.1.2.eq_or_lt with hx'|hx'
  · refine ⟨2,by decide,(z.im-(116/1000))/(94/1000),⟨by linarith,by linarith⟩,?_⟩
    rw [east]
    exact Complex.ext hx'.symm (by dsimp; ring)
  rcases hz.2.1.eq_or_lt with hy|hy
  · refine ⟨1,by decide,(z.re-(2218/1000))/(174/1000),⟨by linarith,by linarith⟩,?_⟩
    rw [south]
    exact Complex.ext (by dsimp; ring) hy
  rcases hz.2.2.eq_or_lt with hy'|hy'
  · refine ⟨3,by decide,((2392/1000)-z.re)/(174/1000),⟨by linarith,by linarith⟩,?_⟩
    rw [north]
    exact Complex.ext (by dsimp; ring) hy'.symm
  exact (hn ⟨⟨hx,hx'⟩,hy,hy'⟩).elim

theorem join : (fourCurve 4).start.center ∈ closure inside := by
  rw [closed_region]
  change (fourCurve 4).start.center.re ∈ Icc (2218/1000) (2392/1000) ∧
    (fourCurve 4).start.center.im ∈ Icc (116/1000) (210/1000)
  norm_num [Set.mem_Icc, fourCurve, micro, Point.center, Q]

end Virial.Rect
