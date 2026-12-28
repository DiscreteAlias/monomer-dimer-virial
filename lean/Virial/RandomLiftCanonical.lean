import Virial.RandomLiftBalanced
import Virial.RandomLiftRealize

/-! A concrete law at every admissible size and the resulting consistency
theorem, with no assumptions on cycle probabilities. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift
open Bass Estimation

variable {n r N : ℕ} {F : Base r}

theorem chart_law [NeZero r] (C : Chart F n N) : IsLift F C.law :=
  ⟨N,_,C.source,C.target,C.uniform,⟨C.ports⟩⟩

def admissible (F : Base r) (n : ℕ) := ∃ N : ℕ, 2*n = F.order*N

def chartAt (F : Base r) (hd : 3 ≤ r) (h : admissible F n) :=
  (chart_exists F (by omega) h.choose_spec).some

def canonical (F : Base r) (hd : 3 ≤ r) (n : ℕ) : Law (Pairing n r) :=
  if h : admissible F n then (chartAt F hd h).law
  else flatLaw (fun _ => (0:Fin 1)) (fun _ => (0:Fin 1))
    ⟨Equiv.refl _,typed.mpr (fun _ => rfl)⟩

theorem canonical_lift (hd : 3 ≤ r) (h : admissible F n) :
    IsLift F (canonical F hd n) := by
  haveI : NeZero r := ⟨by omega⟩
  rw [canonical,dif_pos h]
  exact chart_law _

theorem canonical_recovery {l : Filter ℕ} {order : ℕ → ℕ} (hd : 3 ≤ r) (hl : l ≤ atTop)
    (H : ℕ → Base r) (j : ℕ) (hg : Tendsto order l atTop)
    (hk : Tendsto (fun n => (order n:ℝ)/n) l (𝓝 0))
    (ha : ∀ᶠ n in l, admissible (H j) n) :
    Tendsto (fun n => error (fun i => (H i).characteristic) (fun i => model hd (H i))
      (range (n+1)) j (canonical (H j) hd n) (order n) (depth n r (order n))
        (fun p => observation p (order n))) l (𝓝 0) :=
  random_lift_recovery hd hl H j hg hk (ha.mono fun _ h => canonical_lift hd h)

end Virial.RandomMatching.Inverse.Lift
