import Virial.RectangleTurns
import Virial.ZeroExtraction

/-! Argument principle for the certified rectangle. Every interior
factor z-a contributes one turn, counted once per analytic order.
After all factors have been removed the remaining function has a
continuous logarithm on the closed rectangle. -/
noncomputable section
namespace Virial.Rect
open Set

theorem corner : edge 0 0 ∈ box ∧ edge 0 0 ∉ inside := by
  refine ⟨edge_in (by decide : 0 < 4) (left_mem_Icc.mpr zero_le_one),fun h => ?_⟩
  have hx : 2218 / 1000 < (edge 0 0).re := h.1.1
  rw [west] at hx
  exact lt_irrefl _ hx

theorem wind_sum (s : Finset ℂ) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f box)
    (hs : ∀ z ∈ s, z ∈ inside) (hz : ∀ z ∈ box, f z = 0 → z ∈ s) :
    Winds f (∑ z ∈ s, analyticOrderNatAt f z) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    rw [Finset.sum_empty]
    exact zero_free hf.continuousOn (fun z h he => Finset.notMem_empty z (hz z h he))
  | @insert x s hn ih =>
    have hx := hs x (Finset.mem_insert_self _ _)
    have hsub : inside ⊆ box := by rw [← closed_region]; exact subset_closure
    have h0 : f (edge 0 0) ≠ 0 :=
      fun he => corner.2 (hs _ (hz _ corner.1 he))
    have ht : analyticOrderAt f (edge 0 0) ≠ ⊤ := by
      rw [(hf _ corner.1).analyticOrderAt_eq_zero.mpr h0]
      simp
    obtain ⟨g,hg,hgx,he,ho⟩ := extract hf (hsub hx)
      (hf.analyticOrderAt_ne_top_of_isPreconnected convex_box.isPreconnected
        corner.1 (hsub hx) ht)
    have hs' (z : ℂ) (h : z ∈ s) : z ∈ inside := hs z (Finset.mem_insert_of_mem h)
    have hz' (z : ℂ) (h : z ∈ box) (hgz : g z = 0) : z ∈ s := by
      have hfz : f z = 0 := (congrFun he z).trans
        (show (z-x)^analyticOrderNatAt f x * g z = 0 by rw [hgz,mul_zero])
      exact (Finset.mem_insert.mp (hz z h hfz)).resolve_left (by rintro rfl; contradiction)
    have heq : ∑ z ∈ s, analyticOrderNatAt f z = ∑ z ∈ s, analyticOrderNatAt g z := by
      refine Finset.sum_congr rfl fun z h => ho z (hsub (hs' z h)) ?_
      exact fun hzx => hn (hzx ▸ h)
    rw [Finset.sum_insert hn, heq]
    exact (congrArg (fun w => Winds w (analyticOrderNatAt f x + ∑ z ∈ s,
      analyticOrderNatAt g z)) he).mpr (((linear hx).pow_one _).mul (ih hg hs' hz'))

/-- The finite set is the entire zero set in the open rectangle. -/
theorem count {f : ℂ → ℂ} {n : ℕ} (hf : AnalyticOnNhd ℂ f box)
    (hb : ∀ z ∈ box, z ∉ inside → f z ≠ 0) (hw : Winds f n) :
    ∃ s : Finset ℂ, (∀ z, z ∈ s ↔ z ∈ inside ∧ f z = 0) ∧
      ∑ z ∈ s, analyticOrderNatAt f z = n := by
  classical
  have hfz := finite_zeros compact (convex_box.isConnected ⟨_,corner.1⟩)
    hf corner.1 (hb _ corner.1 corner.2)
  let s := hfz.toFinset
  have hm (z : ℂ) : z ∈ s ↔ z ∈ box ∧ f z = 0 := by
    simp [s]
  have hs (z : ℂ) (h : z ∈ s) : z ∈ inside := by
    obtain ⟨hz,he⟩ := (hm z).mp h
    by_contra hn
    exact hb z hz hn he
  refine ⟨s,fun z => ?_,(wind_sum s hf hs (fun z hz he => (hm z).mpr ⟨hz,he⟩)).unique hw⟩
  refine ⟨fun h => ⟨hs z h,((hm z).mp h).2⟩,fun h => (hm z).mpr ⟨?_,h.2⟩⟩
  rw [← closed_region]
  exact subset_closure h.1

end Virial.Rect
