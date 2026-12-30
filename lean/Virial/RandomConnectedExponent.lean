import Virial.RandomConnectedMargin
import Virial.RandomConnectedCleanTurns

/-!
# A common growth parameter for the two layouts
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

def Sstar := max (normSq (witness false)) (normSq (witness true))

theorem Sstar_bounds : 121/14 < Sstar ∧ Sstar ≤ 9 :=
  ⟨lt_of_lt_of_le (margin false).1 (le_max_left _ _),
    max_le (margin false).2 (margin true).2⟩

theorem Sstar_bound (h : Bool) : Bound (witness h) Sstar := by
  have hs : normSq (witness h) ≤ Sstar := by
    cases h
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact fun s x hx => (extremal _ s x hx).trans
    (mul_le_mul_of_nonneg_right hs (size_nn x))

def bigRoot (S : ℝ) := (S-4+Real.sqrt ((S-4)^2-16))/2
def beta := Real.sqrt (bigRoot Sstar)
def retention : ℝ := 49/50
def decay := retention * beta / 2
def growth := 2 * decay^2

theorem root_spec {S : ℝ} (hl : 121/14 < S) (hu : S ≤ 9) :
    S * bigRoot S = (bigRoot S + 2)^2 ∧ 7/2 < bigRoot S ∧ bigRoot S ≤ 4 := by
  have h0 : 0 ≤ (S-4)^2-16 := by nlinarith
  have hx := Real.sq_sqrt h0
  have hn := Real.sqrt_nonneg ((S-4)^2-16)
  unfold bigRoot
  have hh : 33/14 < Real.sqrt ((S-4)^2-16) := by nlinarith
  have ht : Real.sqrt ((S-4)^2-16) ≤ 3 := by nlinarith
  exact ⟨by nlinarith,by linarith,by linarith⟩

theorem beta_spec :
    Sstar*beta^2 = (beta^2+2)^2 ∧ 7/2 < beta^2 ∧ 9/5 ≤ beta ∧ beta ≤ 2 := by
  obtain ⟨ha,hb,hc⟩ := root_spec Sstar_bounds.1 Sstar_bounds.2
  have hz : 0 ≤ beta := Real.sqrt_nonneg _
  have he : beta^2 = bigRoot Sstar := Real.sq_sqrt (by linarith)
  rw [he]
  exact ⟨ha,hb,by nlinarith,by nlinarith⟩

theorem growth_bounds : 0 ≤ decay ∧ decay ≤ 1 ∧ 5/3 < growth ∧ growth < 2 := by
  obtain ⟨_,hb,hl,hu⟩ := beta_spec
  unfold growth decay retention
  exact ⟨by linarith,by linarith,by nlinarith,by nlinarith⟩

theorem witness_clean (h : Bool) {f : E → ℝ} (hz : ∑ e, f e = 0) (hn : size f ≤ 1)
    (j : ℕ) (s : Bool) (e : E) :
    |iterate (witness h) f j s e| ≤ 42*beta^j :=
  clean_growth (Sstar_bound h) Sstar_bounds.1 Sstar_bounds.2 beta_spec.1
    beta_spec.2.2.1 hz hn j s e

end Window
end Virial.RandomMatching.Connected
