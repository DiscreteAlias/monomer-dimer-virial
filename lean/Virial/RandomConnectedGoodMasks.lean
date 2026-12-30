import Virial.RandomConnectedSampled
import Virial.RandomConnectedHorizon

/-!
# A high probability mask with one-route decay at all required depths
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

variable {n : ℕ} {u v : Stub n 3 → E} {s h : Bool}
  {p σ : Pairing n 3} {z : ℝ} {D : EdgeSet n 3}

variable {l : ℕ}

theorem horizon_error (hn : 0 < n) (l : ℕ) :
    tolerance n (cutoff n l) + l*(67*(tolerance n (cutoff n l)*42)) ≤ decay^l := by
  have hp : (n:ℝ) ≠ 0 := by positivity
  have he : ampl l ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (ampl_bound l))
  apply le_of_eq
  unfold tolerance cutoff
  field_simp
  <;> unfold ampl
  <;> ring

theorem risk_bound (hn : 0 < n) (hc : growth^l ≤ n) :
    failure n (cutoff n l) ≤ risk l := by
  have hp : (n:ℝ) ≠ 0 := by positivity
  have ht := decay_pos
  have he : 0 < ampl l := lt_of_lt_of_le (by norm_num) (ampl_bound _)
  unfold risk
  refine le_trans (b := 2*(66+66*66)*41*(ampl l)^2/((n:ℝ)*(decay^l)^2)) ?_
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (reserve hc))
  apply le_of_eq
  unfold failure cutoff
  field_simp
  <;> ring

def mixes (h : Bool) (hp : ∀ i, v (p i) = u i) (D : EdgeSet n 3) (l : ℕ) :=
  good h hp D (cutoff n l) ∧
  ∀ i, Fork.Mixed (Route.kernel Route.turn (draw (masked hp D)))
      (feature (masked hp D) i) decay 43 l

theorem masks_mix (hu : Fibres u (witness h) false) (hv : Fibres v (witness h) true)
    (hp : ∀ i, v (p i) = u i) (hn : 4 ≤ n)
    (hc : growth^l ≤ n) (ha : ampl l ≤ (25/18)^l) :
    eventMass (Noise.marks n 3 positive) {D | ¬mixes h hp D l} ≤ risk l := by
  obtain ⟨hz,ht⟩ := cut_bounds hc ha
  refine le_trans (Noise.supported_mono _ ?_)
    ((sampled hu hv hp hn hz ht).trans (risk_bound (by omega) hc))
  intro S _ hbad hg
  exact hbad ⟨hg,witness_mixed hg.1 (horizon_error (by omega) _)⟩

end Window
end Virial.RandomMatching.Connected
