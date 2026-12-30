import Virial.RandomConnectedRouteFork

/-!
# Critical-power scaling of the shared-tree contribution
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

namespace Route
variable {X : Type} [Fintype X]

variable {I : Type} [Fintype I] {n l u v : ℕ} {t M D J U : ℝ}

theorem scaled_energy (hn : 0 < n) {K : X → Law (X × X)} {f : I → X → ℝ}
    {w : I → ℝ} (x y : X)
    (ht : 0 ≤ t) (hD : M^2 ≤ D) (hg : D + M^2 ≤ 2*D*t^2)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ U/n)
    (hm : ∀ i, Fork.Mixed K (f i) t M l) (hu : u ≤ l) (hv : v ≤ l)
    (hj : (2*t^2)^(u+v) ≤ J*n) :
    ((2:ℝ)^(u+v))^2 * Fork.energy K f w x y u v ≤
      2^(u+v) / n * (U^2 * D^2 * J) := by
  have h0 := (le_abs_self _).trans (Fork.energy_bound ht hD hg hw hm x y hu hv)
  have hh : (∑ i, w i)^2 ≤ (U/n)^2 :=
    pow_le_pow_left₀ (sum_nonneg fun i _ => hw i) hs 2
  have hx := h0.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (sq_nonneg D)) (by positivity))
  refine (mul_le_mul_of_nonneg_left hx (sq_nonneg ((2:ℝ)^(u+v)))).trans ?_
  calc
    _ = ((2:ℝ)^(u+v) * U^2 * D^2 / (n:ℝ)^2) * (2*t^2)^(u+v) := by
      rw [mul_pow (2:ℝ) (t^2),pow_mul]
      ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hj
        (show 0 ≤ (2:ℝ)^(u+v) * U^2 * D^2 / (n:ℝ)^2 by positivity)).trans_eq ?_
      field_simp
      <;> ring

/-- Arithmetic for the non-tree terms. X is 2^(p-1)/n, so X ≤ n.
The rejection probability is bounded by Q/n. -/
theorem scale_cost {x c H A Q R k η n : ℝ}
    (hx : 0 ≤ x) (hxn : x ≤ n) (hc : 0 ≤ c) (hc' : c ≤ x) (hH : H = A*x)
    (hA : 0 ≤ A) (hk : 0 ≤ k) (hr : 0 ≤ R) (hQ : 0 ≤ Q)
    (hη : n*η ≤ Q) (hη0 : 0 ≤ η)
    (hf : k*(A/n*k) ≤ 1/2) (hn : 0 < n) :
    2*c*(H*η) + H*R + 2*(k*(A/n*k))*(H^2 + H*R + c*H) ≤
      x*(2*A*Q + 2*A*R + 2*k^2*A*(A^2+A)) := by
  have hH0 : 0 ≤ H := hH.symm ▸ mul_nonneg hA hx
  have h1 : c*η ≤ Q := (mul_le_mul_of_nonneg_right (hc'.trans hxn) hη0).trans hη
  have h2 : k*(A/n*k)*(H^2+c*H) ≤ x*k^2*A*(A^2+A) := by
    have he : H^2+c*H ≤ x*n*(A^2+A) := by
      have hh := mul_le_mul_of_nonneg_left hxn hx
      have ht := mul_le_mul_of_nonneg_right hc' hH0
      rw [hH] at ht ⊢
      linarith only [ht,mul_le_mul_of_nonneg_right hh
        (show 0 ≤ A^2+A by positivity)]
    refine (mul_le_mul_of_nonneg_left he (show 0 ≤ k*(A/n*k) by positivity)).trans_eq ?_
    field_simp
    <;> ring
  have h3 := mul_le_mul_of_nonneg_right hf (mul_nonneg hH0 hr)
  have h4 := mul_le_mul_of_nonneg_left h1 hH0
  rw [hH] at h2 h3 h4 ⊢
  linarith only [h2,h3,h4]

end Route
end Virial.RandomMatching.Connected
