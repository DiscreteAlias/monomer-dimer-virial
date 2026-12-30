import Virial.RandomConnectedTurnRows
import Virial.RandomConnectedAcceptance
import Virial.RandomConnectedTerminalRate

/-!
# Conditional physical path rate with no rejection or pair-count assumption
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

namespace Route
variable {X : Type} [Fintype X]

open Residual
variable {n d : ℕ} {x y z : Port n} {B : Mask n d} {U : Rows n}
    {F : Prescription n 3} {a b : Arm n}

variable {u v l k : ℕ} {P : Law (Pairing n 3)} {A w t M D J : ℝ}

def rowCost (U : Rows n) (u v : ℕ) (A : ℝ) :=
  (u+v:ℝ)*(3*((U.card+u+v:ℕ):ℝ)*A)

theorem physical_rate (hA : 0 ≤ A) (hn : 0 < n)
    (hw : ∀ p, P.mass p = if ∀ i, B.right (p i) = B.left i then w else 0)
    (hl : Noise.large B.right A) (hk : (Residual.sources F).card + 2*(u+v+1) ≤ k)
    (ha : A*k ≤ (n:ℝ)) (hf : k*(A/n*k) ≤ (1:ℝ)/2)
    (hp : 0 < prob P F) (hu : (2:ℝ)^u ≤ n) (hv : (2:ℝ)^v ≤ n)
    (hr : Room B F U x y) (hs : side x.1 u ≠ side y.1 v)
    (ht : 0 ≤ t) (hD : M^2 ≤ D) (hg : D + M^2 ≤ 2*D*t^2)
    (hm : ∀ i, Fork.Mixed (kernel turn (draw B)) (feature B i) t M l)
    (hu' : u ≤ l) (hv' : v ≤ l) (hj : (2*t^2)^(u+v) ≤ J*n) :
    refreshed P F (fun p => ((count F U x y u v p:ℝ) - center n u v)^2) ≤
      2^(u+v)/(n:ℝ) * rateConstant u v k d A (rowCost U u v A) D J := by
  refine terminal_rate hA hn hw hl hk ha hf hp hu hv U x y ht hD hg hm hu' hv' hj ?_
  have hh := rejected_bound (by positivity : 0 ≤ A/(n:ℝ)) (draw_small B hA hn hl)
    hr hs (le_refl (U.card+u+v))
  refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n)).trans_eq ?_
  unfold rowCost
  have h0 : (n:ℝ) ≠ 0 := by positivity
  field_simp

theorem rate_of_rows (hA : 0 ≤ A) (hn : 0 < n)
    (hw : ∀ p, P.mass p = if ∀ i, B.right (p i) = B.left i then w else 0)
    (hl : Noise.large B.right A) (hk : (Residual.sources F).card + 2*(u+v+1) ≤ k)
    (ha : A*k ≤ (n:ℝ)) (hf : k*(A/n*k) ≤ (1:ℝ)/2)
    (hp : 0 < prob P F) (hu : (2:ℝ)^u ≤ n) (hv : (2:ℝ)^v ≤ n)
    (hr : Room B F U x y) (hs : side x.1 u ≠ side y.1 v)
    (ht : 0 ≤ t) (hD : M^2 ≤ D) (hg : D + M^2 ≤ 2*D*t^2)
    {g : Fin d → ℕ → Sector d → ℝ} {E ε : ℝ}
    (hz : ∀ i r, |feature B i r - g i 0 (sector B r)| ≤ E)
    (he : ∀ i, ∀ j < l, ∀ r, |average B (g i j) (sector B r) - g i (j+1) (sector B r)| ≤ ε)
    (hc : ∀ i, ∀ j ≤ l, ∀ r, |g i j (sector B r)| + (E+j*ε) ≤ M * t^j)
    (hu' : u ≤ l) (hv' : v ≤ l) (hj : (2*t^2)^(u+v) ≤ J*n) :
    refreshed P F (fun p => ((count F U x y u v p:ℝ) - center n u v)^2) ≤
      2^(u+v)/(n:ℝ) * rateConstant u v k d A (rowCost U u v A) D J := by
  exact physical_rate hA hn hw hl hk ha hf hp hu hv hr hs ht hD hg
    (fun i => mixed_of_rows (hz i) (he i) (hc i)) hu' hv' hj


end Route
end Virial.RandomMatching.Connected

