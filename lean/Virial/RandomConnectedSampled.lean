import Virial.RandomNoiseDrift
import Virial.RandomConnectedRealRows
import Virial.RandomConnectedWitnessMixing

/-!
# Fixed-size mask failure probability, uniformly in the original typed matching
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

variable {n : ℕ} {u v : Stub n 3 → E} {s h : Bool}
  {p σ : Pairing n 3} {z : ℝ} {D : EdgeSet n 3}

def good (h : Bool) (hp : ∀ i, v (p i) = u i) (D : EdgeSet n 3) (z : ℝ) :=
  Accurate (masked hp D) h (tolerance n z) ∧ Noise.large (masked hp D).right 200

theorem both_rows (hu : Fibres u (witness h) false) (hv : Fibres v (witness h) true)
    (hp : ∀ i, v (p i) = u i)
    (hl : Noise.Stable u (Equiv.refl _) D retention 200 z)
    (hr : Noise.Stable v p.symm D retention 200 z) : good h hp D z := by
  have hz : 0 ≤ z := le_trans zero_le_one hl.unit
  refine ⟨⟨by unfold tolerance; positivity,proportions hv hr,?_⟩,hr.classes⟩
  intro x i
  rw [port_table,target]
  rcases x with ⟨_|_,x⟩
  · exact ratios hv hr _ _
  exact ratios hu hl _ _

def failure (n : ℕ) (z : ℝ) := 2*((66:ℝ)+66*66)*(41*n/z^2)

open Noise in
theorem sampled (hu : Fibres u (witness h) false) (hv : Fibres v (witness h) true)
    (hp : ∀ i, v (p i) = u i) (hn : 4 ≤ n) (hz : 1 ≤ z) (ht : 200*z ≤ n) :
    eventMass (Noise.marks n 3 positive) {D | ¬good h hp D z} ≤ failure n z := by
  have hx := Noise.accuracy positive unit (by decide : 3 ≤ 3) hn
    (zero_lt_one.trans_le hz) hu.separated (Equiv.refl _)
  have hy := Noise.accuracy positive unit (by decide : 3 ≤ 3) hn
    (zero_lt_one.trans_le hz) hv.separated p.symm
  refine le_trans ?_ ((add_le_add hx hy).trans_eq (by unfold failure; norm_num <;> ring))
  refine (Noise.supported_mono _ ?_).trans (error_union _ (Set.Subset.refl _))
  intro S hS hbad
  by_contra he
  have h₁ : Noise.Accurate u (Equiv.refl _) S retention z :=
    Classical.byContradiction fun H => he (Or.inl H)
  have h₂ : Noise.Accurate v p.symm S retention z :=
    Classical.byContradiction fun H => he (Or.inr H)
  have hs : S.card = Noise.removed n 3 retention := Noise.deletion_size hS
  exact hbad (both_rows hu hv hp ⟨h₁,allowance hu (by omega) hz ht,hs⟩
    ⟨h₂,allowance hv (by omega) hz ht,hs⟩)

end Window
end Virial.RandomMatching.Connected
