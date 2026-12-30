import Virial.RandomConnectedTurnTable
import Virial.RandomConnectedBitCount

/-!
# Both witness masks give the terminal-path estimate from frequency and one-step errors
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

set_option maxHeartbeats 1000000

variable {n l : ℕ} {B : Mask n 67} {h : Bool} {δ : ℝ}

def reference (h : Bool) (i : Label) (j : ℕ) (s : Sector 67) :=
  idealWalk (witness h) i j s.1 s.2

theorem witness_mixed (hg : Accurate B h δ) (hd : δ+l*(67*(δ*42)) ≤ decay^l)
    (i : Label) : Fork.Mixed (Route.kernel Route.turn (draw B)) (feature B i) decay 43 l := by
  obtain ⟨ht,hu,_⟩ := growth_bounds
  have hz := hg.nonneg
  rw [show (43:ℝ) = 42+1 by norm_num]
  refine mixed_at_depth (g := reference h i) (ε := 67*(δ*42)) (E := δ)
    (by positivity) ht hu zero_le_one ?_ ?_ ?_ (by simpa using hd)
  · intro x
    change |feature B i x - initial i (shade B x)| ≤ δ
    rw [feature,initial,atom]
    have hb := abs_le.mp (hg.frequencies i)
    exact abs_le.mpr ⟨by linarith only [hb.2],by linarith only [hb.1]⟩
  · intro j hj x
    have hf (a : Sector 67) : |reference h i j a| ≤ 42 :=
      (ideal_decay i h j a.1 a.2).trans (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ ht hu))
    exact one_turn hg x (reference h i j) hf
  intro j hj x
  exact ideal_decay i h j x.1 (shade B x)

theorem witness_path {P : Law (Pairing n 3)} {w : ℝ} {u v k : ℕ}
    {U : Rows n} {Fz : Prescription n 3} {x y : Port n}
    (hg : Accurate B h δ) (hd : δ+l*(67*(δ*42)) ≤ decay^l) (hn : 0 < n)
    (hw : ∀ p, P.mass p = if ∀ i, B.right (p i) = B.left i then w else 0)
    (hl : Noise.large B.right 200) (hk : (Residual.sources Fz).card + 2*(u+v+1) ≤ k)
    (ha : (200:ℝ)*k ≤ (n:ℝ)) (hf : k*((200:ℝ)/n*k) ≤ (1:ℝ)/2)
    (hp : 0 < prob P Fz) (hu : (2:ℝ)^u ≤ n) (hv : (2:ℝ)^v ≤ n)
    (hr : Room B Fz U x y) (hs : side x.1 u ≠ side y.1 v)
    (hu' : u ≤ l) (hv' : v ≤ l) (hj : growth^(u+v) ≤ n) :
    refreshed P Fz (fun p => ((Route.count Fz U x y u v p:ℝ) - Route.center n u v)^2) ≤
      2^(u+v)/(n:ℝ) * rateConstant u v k 67 200 (rowCost U u v 200) 3000 1 := by
  have hc : (3000:ℝ) + 43^2 ≤ 2*3000*decay^2 := by
    have h0 := growth_bounds.2.2.1
    unfold growth at h0
    linarith
  exact Route.physical_rate (by norm_num) hn hw hl hk ha hf hp hu hv hr hs growth_bounds.1
    (by norm_num) hc (witness_mixed hg hd) hu' hv' (by rw [one_mul]; exact hj)

end Window
end Virial.RandomMatching.Connected
