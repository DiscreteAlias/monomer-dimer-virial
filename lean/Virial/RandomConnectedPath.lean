import Virial.RandomConnectedFork

/-!
# Two raw path comparisons suffice for the squared centered cost

The same correction (mu) must occur in the first moment and twice in
the second. This keeps the linear term out of the upper bound.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

variable {n r m : ℕ} {P : Law (Pairing n r)} {A : ℝ}

namespace Fork
variable {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]

theorem centered_moment (Q : Law Y) (Z : Y → ℝ) (c : ℝ) :
    expectation Q (fun p => (Z p - c)^2) =
      expectation Q (fun p => (Z p)^2) - 2*c*expectation Q Z + c^2 := by
  have hc : c^2 = ∑ p, Q.mass p * c^2 := by rw [← sum_mul,Lift.total,one_mul]
  unfold expectation
  conv_rhs => rw [hc, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun p _ => by ring

theorem path_bound {K : X → Law (X × X)} {t M D c ε γ μ : ℝ} {l : ℕ}
    {f : I → X → ℝ} {w : I → ℝ} {x y : X} {u v : ℕ} {Q : Law Y} {Z : Y → ℝ}
    (ht : 0 ≤ t) (hD : M^2 ≤ D) (hg : D + M^2 ≤ 2 * D * t^2)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, Mixed K (f i) t M l) (hu : u ≤ l) (hv : v ≤ l)
    (hc : 0 ≤ c) (h₁ : c * (1+μ) ≤ expectation Q Z + ε)
    (h₂ : expectation Q (fun p => (Z p)^2) ≤ c^2 * (1+2*μ+energy K f w x y u v) + γ) :
    expectation Q (fun p => (Z p - c)^2) ≤
      γ + 2*c*ε + c^2 * ((∑ i, w i)^2 * D^2 * t^(2*(u+v))) := by
  have he := (le_abs_self _).trans (energy_bound ht hD hg hw hf x y hu hv)
  rw [centered_moment]
  linarith only [mul_le_mul_of_nonneg_left h₁ hc,h₂,
    mul_le_mul_of_nonneg_left he (sq_nonneg c)]

theorem critical_power {n p : ℕ} (hn : 0 < n) {t H : ℝ}
    (hg : (2*t^2)^p ≤ H*n) :
    ((2:ℝ)^p / (3*n))^2 * t^(2*p) ≤ ((2:ℝ)^p / (3*n)) * (H/3) := by
  rw [pow_mul, sq ((2:ℝ)^p / (3*n)), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_mul_eq_mul_div, ← mul_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

end Fork

end Virial.RandomMatching.Connected
