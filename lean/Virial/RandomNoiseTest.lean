import Virial.RandomNoiseInterior
import Virial.RandomNoiseEnds

/-! One-count testing for two fixed bases. Exact-size deletion is followed by uniform rematching of the exposed stubs and a single conditioning on simplicity. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open Bass
variable {r : ℕ} {a : ℝ} {F G : Base r} {l : Filter ℕ}

/-- For fixed nominal retention a, some positive logarithmic window works
for every growing order in that window. Equality is on the consistent side.
The event being observed and the experiment are both concrete. -/
theorem threshold [l.NeBot] (hd : 3 ≤ r) (hl : l ≤ atTop)
    (ha : 0 ≤ a) (hu : a ≤ 1) (hne : F.characteristic ≠ G.characteristic)
    (hF : ∀ᶠ n in l, admissible F n) (hG : ∀ᶠ n in l, admissible G n) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ → ℕ, Tendsto k l atTop → logRange l k c →
      (tests (experiment F hd ha) (experiment G hd ha) k l ↔
        ∃ z ∈ Profile.changed (F.profile hd ha hu) (G.profile hd ha hu),
          Real.sqrt ((r:ℝ)-1) ≤ a * Real.sqrt ‖z‖) := by
  rcases ha.eq_or_lt with he|h₀
  · subst a
    exact ⟨1,zero_lt_one,fun k _ _ => threshold_zero F G hd k⟩
  rcases hu.eq_or_lt with he|h₁
  · subst a
    exact threshold_one hd hl hne hF hG
  exact threshold_of_forward hd hl ha hu hne hF hG (forward_interior hd hl h₀ h₁ hF)
    (forward_interior hd hl h₀ h₁ hG)

end Virial.RandomMatching.Inverse.Noise
