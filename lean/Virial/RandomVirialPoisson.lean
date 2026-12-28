import Virial.RandomVirialWeights
import Virial.RandomPoissonTransfer

/-! Transport the exact virial weights under the growing count coupling. -/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inventory

variable {n r : ℕ} {c : ℝ}

theorem virialPrefix_extend (p : Pairing n r) (m : ℕ) :
    virialPrefix r m (extend (observed m p)) = virialPrefix r m (circuitCount p) := by
  unfold virialPrefix orderMax
  apply congrArg sSup
  ext x
  simp only [Set.mem_setOf_eq]
  refine exists_congr fun i => and_congr_right fun _ => and_congr_right fun hi => ?_
  rw [cycleTarget_congr (c := extend (observed m p)) (d := circuitCount p)
    (j := i) r (fun j hj => extend_observed p j (hj.trans hi))]

/-- The same coupling works for the full virial maximum, with the limiting
denominator already in place. -/
theorem virial_poisson_transfer (hr : 3 ≤ r) (hc : 0 < c)
    (hu : c < 1 / Real.log ((r:ℝ)-1)) {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (J : ∀ n, Table n r (logCut c n))
    (hj : ∀ᶠ n in atTop, Marginals (J n) ∧ 1 - ε n ≤ agreement (J n))
    {δ a : ℝ} (hd : 0 < δ) (ha : 0 < a) :
    ∀ᶠ n in atTop, 1 - δ < onMatch (J n) (fun p v =>
      |fullVirial p - virialPrefix r (logCut c n) (extend v)| < a) := by
  have hg := virial_prefix_approximation hr hc hu ha (by positivity : 0 < δ/2)
  filter_upwards [eventually_ge_atTop r,hj,hg,he.eventually (gt_mem_nhds
    (by positivity : 0 < δ/2))] with n hn h₁ h₂ h₃
  have h₄ := onMatch_lower hn h₁.1
    (fun p => |fullVirial p - virialPrefix r (logCut c n) (circuitCount p)| < a)
    (fun p v => |fullVirial p - virialPrefix r (logCut c n) (extend v)| < a)
    (fun p => by simp only [virialPrefix_extend])
  linarith only [h₁.2,h₂,h₃,h₄]

end Virial.RandomMatching.Inventory
