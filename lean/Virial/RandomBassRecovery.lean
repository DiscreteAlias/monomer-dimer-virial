import Virial.RandomBassGraph
import Virial.RandomSingleLift

/-! The estimator now takes a catalogue of actual connected graphs and
returns the characteristic polynomial of the selected adjacency matrix. -/
noncomputable section
open Filter Topology Finset
open scoped Classical

namespace Virial.RandomMatching.Inverse.Bass
open Estimation

variable {d : ℕ} {l : Filter ℕ} {k : ℕ → ℕ}
  {P : (n : ℕ) → Law (Pairing n d)}

def model (hd : 3 ≤ d) (F : Base d) : Means :=
  (F.profile hd (show (0:ℝ) ≤ 1 by norm_num) le_rfl).means

theorem model_formula (hd : 3 ≤ d) (F : Base d) (n : ℕ) :
    (model hd F).rate n = if n = 0 then 0 else
      ((nonbacktracking F.graph)^(2*(n+1))).trace / (4*((n:ℝ)+1)) := by
  unfold model Base.profile
  rw [graph_rates]
  simp

theorem recover_polynomial (hd : 3 ≤ d) (hl : l ≤ atTop)
    (F : ℕ → Base d) (h : ℕ) (hg : Tendsto k l atTop)
    (hk : Tendsto (fun n => (k n:ℝ)/n) l (𝓝 0)) (co : CoverInput P (model hd (F h)) l) :
    Tendsto (fun n => error (fun i => (F i).characteristic) (fun i => model hd (F i))
      (range (n+1)) h (P n) (k n) (depth n d (k n)) (fun p => observation p (k n))) l (𝓝 0) := by
  let H := fun i => (F i).profile hd (show (0:ℝ) ≤ 1 by norm_num) le_rfl
  have hu := cover_recovery hd hl H h hg hk co
  refine squeeze_zero' (Eventually.of_forall fun _ => event_nonneg _ _) ?_ hu
  refine Eventually.of_forall fun n => eventMass_mono _ ?_
  intro p hp he
  let j := selectIndex (fun i => productLaw (model hd (F i)) (depth n d (k n))) (range (n+1))
    (readCount n d (k n) (depth n d (k n)) (observation p (k n)))
  exact hp (Base.characteristic_eq (F := F j) (H := F h) hd zero_le_one le_rfl he)

end Virial.RandomMatching.Inverse.Bass
