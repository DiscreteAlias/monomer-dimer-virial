import Virial.RandomBicycleTilt

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle.Explore

theorem collect {ι α : Type} [DecidableEq α] (f : ι → α) (u : Finset α) (s : Finset ι)
    (g : ι → ℝ) (h : ∀ i ∈ s, f i ∈ u) :
    ∑ i ∈ s, g i = ∑ y ∈ u, ∑ i ∈ s.filter (fun i => f i = y), g i := by
  simp only [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i hi => by simp [h i hi]

end Virial.RandomMatching.Bicycle.Explore
