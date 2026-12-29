import Virial.RandomBicycleCells

noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching.Bicycle.Explore
open Inverse Inverse.Estimation Inverse.Lift Inverse.Bass Inverse.Noise

variable {N M : ℕ} {F : Base 9} {B ε : ℝ}

theorem Routing.grouped {C : Chart F (sheets N) N} (hn : 0 < N)
    (R : Routing C (order N) M B) :
    Grouped C (M * coreConstant) B 13 := by
  refine ⟨_,R.G,R.H,?_,R.identity⟩
  intro h hh
  refine mark_bound C hn (R.sizes h hh) M ?_ _ ?_
  · intro i hi
    obtain ⟨ha,hb⟩ := R.tagged h hh i hi
    exact mem_product.mpr ⟨ha,mem_range.mpr hb⟩
  · intro i hi
    rw [R.weight h hh i hi,abs_of_nonneg (base_nonneg _ _ _ _)]

theorem routed_concentration (hF : F.order = 48) (hb : 1 ≤ B)
    (h : ∀ᶠ N in atTop, ∀ C : Chart F (sheets N) N,
      canonical F (by decide) (sheets N) = C.law → Nonempty (Routing C (order N) M B))
    (hε : 0 < ε) :
    Tendsto (fun N => eventMass (afterNine F N)
      (largeDeviation (beforeNine F N) (order N) (ε * signal N))) atTop (𝓝 0) := by
  refine grouped_concentration (e := 13) hF
    (show 0 ≤ M * coreConstant by unfold coreConstant; positivity) hb ?_ hε
  filter_upwards [h,eventually_gt_atTop 0] with N hh hn
  intro C he
  exact (hh C he).some.grouped hn

end Virial.RandomMatching.Bicycle.Explore
