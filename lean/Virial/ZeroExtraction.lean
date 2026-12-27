import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic

/-! On a connected compact set with a nonzero witness, there are
finitely many zeros. Divide out the full analytic order of one zero
at a time, keeping the orders at all other points unchanged. -/
noncomputable section
namespace Virial.Rect
open Set Filter
open scoped Topology

variable {K : Set ℂ} {f : ℂ → ℂ}

theorem finite_zeros (hk : IsCompact K) (hc : IsConnected K)
    (hf : AnalyticOnNhd ℂ f K) {x : ℂ} (hx : x ∈ K) (hne : f x ≠ 0) :
    (K \ f ⁻¹' {0}ᶜ).Finite := by
  by_contra h
  obtain ⟨y,hy,ha⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h hk diff_subset
  exact mem_codiscreteWithin_accPt.mp
    (hf.preimage_zero_mem_codiscreteWithin hne hx hc) y hy ha

theorem extract (hf : AnalyticOnNhd ℂ f K) {x : ℂ} (hx : x ∈ K)
    (hfin : analyticOrderAt f x ≠ ⊤) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g K ∧ g x ≠ 0 ∧
      f = (fun z => (z-x)^analyticOrderNatAt f x * g z) ∧
      ∀ y ∈ K, y ≠ x → analyticOrderNatAt f y = analyticOrderNatAt g y := by
  classical
  let n := analyticOrderNatAt f x
  let H : ℂ → ℂ := fun z => (z-x)^n
  have hH (y : ℂ) : AnalyticAt ℂ H y :=
    (analyticAt_id.sub analyticAt_const).pow _
  have hn (y : ℂ) (hy : y ≠ x) : H y ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hy)
  obtain ⟨u,hu,hux,he⟩ := ((hf x hx).analyticOrderNatAt_eq_iff hfin).mp rfl
  let g (y : ℂ) := if y = x then u y else f y / H y
  have he' : f = H * g := by
    funext y
    rw [Pi.mul_apply]
    by_cases hy : y = x
    · subst y
      rw [show g x = u x by simp [g]]
      exact he.self_of_nhds
    rw [show g y = f y / H y by simp [g,hy], mul_div_cancel₀ _ (hn y hy)]
  have hg : AnalyticOnNhd ℂ g K := by
    intro y hy
    by_cases h : y = x
    · subst y
      apply hu.congr
      filter_upwards [he] with z hz
      by_cases ht : z = x
      · simp [g,ht]
      have heq : f z = H z * u z := hz
      rw [show g z = f z / H z by simp [g,ht], heq, mul_div_cancel_left₀ _ (hn z ht)]
    apply ((hf y hy).div (hH y) (hn y h)).congr
    filter_upwards [isOpen_compl_singleton.mem_nhds (show y ∈ ({x} : Set ℂ)ᶜ from h)] with z hz
    simp [g,show z ≠ x from hz]
  refine ⟨g,hg,by simpa [g] using hux,he',?_⟩
  intro y hy hne
  have ho : analyticOrderAt H y = 0 := (hH y).analyticOrderAt_eq_zero.mpr (hn y hne)
  unfold analyticOrderNatAt
  rw [he',analyticOrderAt_mul (hH y) (hg y hy), ho,zero_add]

end Virial.Rect
