import Virial.RandomConnectedGoodMasks

/-!
# The sampled mask controls physical paths after the pooled rematching
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

variable {n : ℕ} {u v : Stub n 3 → E} {s h : Bool}
  {p σ : Pairing n 3} {z : ℝ} {D : EdgeSet n 3}

variable {l a b k : ℕ}

theorem half_depth (hc : growth^l ≤ n) (ha : 2*a ≤ l) : (2:ℝ)^a ≤ n := by
  have hg := growth_bounds.2.2.1
  calc
    _ ≤ (growth^2)^a := pow_le_pow_left₀ (by norm_num) (by nlinarith) _
    _ ≤ growth^l := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) ha
    _ ≤ _ := hc

theorem sampled_path {U : Rows n} {Fz : Prescription n 3} {x y : Port n}
    {hp : ∀ i, v (p i) = u i} (hm : mixes h hp D l) (hn : 0 < n)
    (hc : growth^l ≤ n) (ha : 2*a ≤ l) (hb : 2*b ≤ l)
    (hk : (Residual.sources Fz).card + 2*(a+b+1) ≤ k)
    (hz : (200:ℝ)*k ≤ (n:ℝ)) (hf : k*((200:ℝ)/n*k) ≤ (1:ℝ)/2)
    (hq : 0 < prob (Noise.scatter (Noise.pooled u D) p) Fz)
    (hr : Room (masked hp D) Fz U x y) (hs : side x.1 a ≠ side y.1 b) :
    refreshed (Noise.scatter (Noise.pooled u D) p) Fz
      (fun q => ((Route.count Fz U x y a b q:ℝ) - Route.center n a b)^2) ≤
      2^(a+b)/(n:ℝ) * rateConstant a b k 67 200 (rowCost U a b 200) 3000 1 := by
  obtain ⟨w,hw⟩ := Noise.marked_flat hp D
  have hg := growth_bounds.2.2.1
  exact witness_path hm.1.1 (horizon_error hn l) hn hw hm.1.2 hk hz hf hq
    (half_depth hc ha) (half_depth hc hb) hr hs (by omega) (by omega)
    ((pow_le_pow_right₀ (by linarith : 1 ≤ growth) (by omega : a+b ≤ l)).trans hc)

end Window
end Virial.RandomMatching.Connected
