import Virial.RandomLogTransfer

/-! Coefficientwise bounds for polynomials in counts of fixed subgraphs. -/
noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching

abbrev Obs (r : ℕ) := ∀ n, Pairing n r → ℝ
variable {r : ℕ}

def Bdd (f : Obs r) : Prop :=
  ∀ k : ℕ, ∃ M : ℝ, ∀ᶠ n in atTop, pairAvg (fun p => |f n p| ^ k) ≤ M

def Tiny (f : Obs r) : Prop :=
  Tendsto (fun n => pairAvg (fun p => |f n p|)) atTop (𝓝 0)

def logAt (f : PowerSeries ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ range j, ((-1 : ℝ)^i / (i+1)) * PowerSeries.coeff j ((f-1)^(i+1))

end Virial.RandomMatching
