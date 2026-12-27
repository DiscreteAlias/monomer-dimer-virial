import Virial.HalfPlane
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Existence for a finite family of reference equations. Minimize the
displacement of a point in a compact image. Strict contraction forces
the minimum to be zero. No convergence test on the proposals is used. -/
noncomputable section
namespace Virial.Forward
open Finset

variable {ι : Type*} (L : ι → List ι)

def next (z : ι → ℂ) (x : ι → ℂ) (i : ι) := (denom (z i) x (L i))⁻¹
def Lower (x : ι → ℂ) := ∀ i, (x i).im < 0

theorem next_lower {z x : ι → ℂ} (hz : ∀ i, 0 < (z i).im) (hx : ∀ i, (x i).im ≤ 0) :
    Lower (next L z x) :=
  fun i => inv_lower ((hz i).trans_le (denom_im hx _ _))

theorem continuous_denom (z : ℂ) (l : List ι) : Continuous (fun x : ι → ℂ => denom z x l) := by
  have hs : Continuous (fun x : ι → ℂ => (l.map x).sum) := by
    induction l with
    | nil => simp; exact continuous_const
    | cons i l ih => simpa only [List.map_cons, List.sum_cons] using (continuous_apply i).add ih
  exact continuous_const.sub hs

variable [Fintype ι] [Nonempty ι]

def peak (x y : ι → ℂ) := univ.sup' univ_nonempty (fun i => gap (x i) (y i))

theorem le_peak (x y : ι → ℂ) (i : ι) : gap (x i) (y i) ≤ peak x y :=
  Finset.le_sup' (fun j => gap (x j) (y j)) (mem_univ i)

theorem peak_pos {x y : ι → ℂ} (hx : Lower x) (hy : Lower y) (h : x ≠ y) :
    0 < peak x y := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp h
  exact lt_of_lt_of_le (div_pos (pow_pos (norm_sub_pos_iff.mpr hi) _)
    (mul_pos_of_neg_of_neg (hx i) (hy i))) (le_peak x y i)

theorem decrease {z w x y : ι → ℂ} (hz : ∀ i, 0 < (z i).im) (hw : ∀ i, 0 < (w i).im)
    (hx : Lower x) (hy : Lower y) (h : ∀ i, gap (z i) (w i) < peak x y) :
    peak (next L z x) (next L w y) < peak x y := by
  rw [peak, Finset.sup'_lt_iff]
  intro i _
  rw [next, next, gap_inv ((hz i).trans_le (denom_im (fun j => (hx j).le) _ _))
    ((hw i).trans_le (denom_im (fun j => (hy j).le) _ _))]
  exact denom_gap (hz i) (hw i) hx hy (h i) (le_peak x y) _

theorem compare {z w x y : ι → ℂ} {b : ℝ} (hz : ∀ i, 0 < (z i).im)
    (hw : ∀ i, 0 < (w i).im) (hx : Lower x) (hy : Lower y)
    (ex : next L z x = x) (ey : next L w y = y) (h : ∀ i, gap (z i) (w i) ≤ b) (i : ι) :
    gap (x i) (y i) ≤ b := by
  apply (le_peak x y i).trans
  by_contra! he
  have hh := decrease L hz hw hx hy (fun j => (h j).trans_lt he)
  rw [ex, ey] at hh
  exact lt_irrefl _ hh

theorem unique_lower {z : ℂ} (hz : 0 < z.im) {x y : ι → ℂ}
    (hx : Lower x) (hy : Lower y)
    (ex : next L (fun _ => z) x = x) (ey : next L (fun _ => z) y = y) : x = y := by
  by_contra h
  have hp := peak_pos hx hy h
  have hlt := decrease L (z := fun _ => z) (w := fun _ => z) (fun _ => hz) (fun _ => hz)
    hx hy (fun _ => by simpa [gap] using hp)
  rw [ex, ey] at hlt
  exact lt_irrefl _ hlt

theorem exists_lower {z : ℂ} (hz : 0 < z.im) :
    ∃ x, Lower x ∧ next L (fun _ => z) x = x := by
  let K : Set ℂ := Metric.closedBall 0 z.im⁻¹ ∩ {a | a.im ≤ 0}
  let S := Set.pi (Set.univ : Set ι) (fun _ => K)
  let F := next L (fun _ => z)
  have hc : IsCompact S := isCompact_univ_pi fun _ =>
    (isCompact_closedBall _ _).inter_right (isClosed_le Complex.continuous_im continuous_const)
  have h0 : (fun _ : ι => (0:ℂ)) ∈ S := by
    intro i _
    simp [K, hz.le]
  have hd (x : ι → ℂ) (hx : x ∈ S) (i : ι) :
      z.im ≤ (denom z x (L i)).im :=
    denom_im (fun j => (hx j (Set.mem_univ j)).2) z _
  have hl (x : ι → ℂ) (hx : x ∈ S) : Lower (F x) := fun i => inv_lower (hz.trans_le (hd x hx i))
  have hm : Set.MapsTo F S S := by
    intro x hx i _
    refine ⟨?_, (hl x hx i).le⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖(denom z x (L i))⁻¹‖ ≤ _
    rw [norm_inv]
    exact inv_anti₀ hz ((hd x hx i).trans
      ((le_abs_self _).trans (Complex.abs_im_le_norm _)))
  have hf : ContinuousOn F S := by
    apply continuousOn_pi.mpr
    intro i
    exact (continuous_denom z (L i)).continuousOn.inv₀ (fun x hx => upper_ne (hz.trans_le (hd x hx i)))
  have hg : ContinuousOn (fun x => peak (F x) (F (F x))) S := by
    apply ContinuousOn.finset_sup'_apply (f:=fun i x => gap (F x i) (F (F x) i))
    intro i _
    have h₁ := (continuous_apply i).comp_continuousOn hf
    have h₂ := (continuous_apply i).comp_continuousOn (hf.comp hf hm)
    exact ((h₁.sub h₂).norm.pow 2).div
      ((Complex.continuous_im.comp_continuousOn h₁).mul
        (Complex.continuous_im.comp_continuousOn h₂))
      (fun x hx => (mul_pos_of_neg_of_neg (hl x hx i) (hl _ (hm hx) i)).ne')
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn ⟨_, h0⟩ hg
  refine ⟨F x, hl x hx, ?_⟩
  by_contra he
  have hp := peak_pos (hl x hx) (hl _ (hm hx)) (Ne.symm he)
  have hlt := decrease L (z := fun _ => z) (w := fun _ => z) (fun _ => hz) (fun _ => hz)
    (hl x hx) (hl _ (hm hx)) (fun _ => by simpa [gap] using hp)
  exact (not_lt_of_ge (hmin (hm hx))) hlt

end Virial.Forward
