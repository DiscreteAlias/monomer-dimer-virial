import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.Linarith

/-! Change of argument measured in radians. Continuous logarithms need
only exist along the individual pieces. The covering map gives both
uniqueness of their changes and a global logarithm in the zero-free case. -/
noncomputable section
namespace Virial.Rect
open Set Complex

def Change (f : ℝ → ℂ) (a b d : ℝ) : Prop :=
  ∃ L : ℝ → ℂ, ContinuousOn L (Icc a b) ∧ (∀ t ∈ Icc a b, exp (L t) = f t) ∧
    (L b).im - (L a).im = d

variable {f g : ℝ → ℂ} {a b d e : ℝ}

theorem Change.unique (h : Change f a b d) (k : Change f a b e) (hab : a ≤ b) : d = e := by
  obtain ⟨L,hL,hl,rfl⟩ := h
  obtain ⟨M,hM,hm,rfl⟩ := k
  have he (t : ℝ) (ht : t ∈ Icc a b) : exp ((L-M) t) = 1 := by
    rw [Pi.sub_apply, exp_sub, hl t ht, ← hm t ht, div_self (exp_ne_zero _)]
  have eq : (L-M) a = (L-M) b :=
    isCoveringMap_exp.constOn_of_comp isPreconnected_Icc (hL.sub hM)
      (fun x hx y hy => Subtype.ext ((he x hx).trans (he y hy).symm))
      (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  have h := congrArg Complex.im eq
  simp only [Pi.sub_apply, sub_im] at h
  linarith

theorem Change.mul (h : Change f a b d) (k : Change g a b e) :
    Change (fun t => f t * g t) a b (d+e) := by
  obtain ⟨L,hL,hl,rfl⟩ := h
  obtain ⟨M,hM,hm,rfl⟩ := k
  refine ⟨L+M,hL.add hM,fun t ht => ?_,?_⟩
  · rw [Pi.add_apply, exp_add, hl t ht, hm t ht]
  simp only [Pi.add_apply, add_im]
  ring

theorem Change.right (hf : ContinuousOn f (Icc a b))
    (hs : ∀ t ∈ Icc a b, f t ∈ slitPlane) :
    Change f a b ((f b).arg - (f a).arg) :=
  ⟨_,hf.clog hs,fun t ht => exp_log (slitPlane_ne_zero (hs t ht)),by simp [log_im]⟩

theorem Change.left (hf : ContinuousOn f (Icc a b))
    (hs : ∀ t ∈ Icc a b, -f t ∈ slitPlane) :
    Change f a b ((-f b).arg - (-f a).arg) := by
  refine ⟨fun t => log (-f t) + log (-1), (hf.neg.clog hs).add continuousOn_const, ?_, ?_⟩
  · intro t ht
    rw [exp_add, exp_log (slitPlane_ne_zero (hs t ht)), exp_log (by simp : (-1:ℂ) ≠ 0)]
    simp
  simp only [add_im, log_im]
  ring

theorem continuous_log {K : Set ℂ} (hk : Convex ℝ K) (hne : K.Nonempty) {F : ℂ → ℂ}
    (hc : ContinuousOn F K) (hz : ∀ z ∈ K, F z ≠ 0) :
    ∃ L : ℂ → ℂ, ContinuousOn L K ∧ ∀ z ∈ K, exp (L z) = F z := by
  classical
  letI := hk.contractibleSpace hne
  letI := hk.locPathConnectedSpace
  let f : C(K, ℂ) := ⟨K.restrict F, continuousOn_iff_continuous_restrict.mp hc⟩
  obtain ⟨x,hx⟩ := hne
  obtain ⟨G,⟨_,hG⟩,_⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts f
    (a₀:=⟨x,hx⟩) (exp_log (hz x hx)) (fun z => hz z.1 z.2)
  let L (z : ℂ) := if h : z ∈ K then G ⟨z,h⟩ else 0
  refine ⟨L,continuousOn_iff_continuous_restrict.mpr ?_,?_⟩
  · have he : K.restrict L = G := by
      funext z
      simp [Set.restrict, L, z.property]
    rw [he]
    exact G.continuous
  intro z hz'
  rw [show L z = G ⟨z,hz'⟩ by simp [L,hz']]
  exact congrFun hG ⟨z,hz'⟩

end Virial.Rect
