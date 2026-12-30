import Virial.RandomConnectedBalance

/-!
# A parity-preserving second difference

Algebra behind removal of the two stationary poles in signed
one-anchor completions. The input sequence is indexed by physical
edge count. No truncation of the initial conditions is implicit.
-/
noncomputable section
open Finset
namespace Virial.RandomMatching.Connected

def stencil (q : ℝ) (f : ℕ → ℝ) (t : ℕ) :=
  f (t+4) - 2*q^2*f (t+2) + q^4*f t

theorem kill_affine (q a b : ℝ) (t : ℕ) :
    stencil q (fun j => (a*j+b)*q^j) t = 0 := by
  simp only [stencil, Nat.cast_add, Nat.cast_ofNat, pow_add]
  ring

theorem keep_quadratic (q r a : ℝ) (t : ℕ) :
    stencil q (fun j => a*(j:ℝ)^2*r^j) t =
      a*r^t*((r^2-q^2)^2*(t:ℝ)^2 + 8*r^2*(r^2-q^2)*t + 8*r^2*(2*r^2-q^2)) := by
  simp only [stencil, Nat.cast_add, Nat.cast_ofNat, pow_add]
  ring

theorem leading_ne {q r a : ℝ} (ha : a ≠ 0) (hr : 0 < r) (h : r < q) :
    a*(r^2-q^2)^2 ≠ 0 := by
  have hlt : r^2 < q^2 := by nlinarith
  exact mul_ne_zero ha (pow_ne_zero _ (sub_ne_zero.mpr hlt.ne))

theorem stencil_add (q : ℝ) (f g : ℕ → ℝ) (t : ℕ) :
    stencil q (fun i => f i + g i) t = stencil q f t + stencil q g t := by
  unfold stencil
  ring

/-- A stem convoluted with a loop whose nonstationary part has
coefficients b. After one difference only the entering coefficient
of the loop is left. The summation is in steps of two. -/
def stem (q : ℝ) (b : ℕ → ℝ) (m : ℕ) :=
  ∑ i ∈ range (m+1), (q^2)^(m-i)*b i

theorem stem_step (q : ℝ) (b : ℕ → ℝ) (m : ℕ) :
    stem q b (m+1) = q^2*stem q b m + b (m+1) := by
  unfold stem
  rw [sum_range_succ, mul_sum]
  simp only [Nat.sub_self, pow_zero, one_mul]
  congr 1
  refine sum_congr rfl ?_
  intro i hi
  rw [mem_range] at hi
  rw [show m+1-i = m-i+1 by omega, pow_succ]
  ring

theorem stem_twice (q : ℝ) (b : ℕ → ℝ) (m : ℕ) :
    stem q b (m+2) - 2*q^2 * stem q b (m+1) + q^4 * stem q b m =
      b (m+2) - q^2*b (m+1) := by
  rw [stem_step q b (m+1), stem_step q b m]
  ring

theorem stem_bound {q r C : ℝ} {b : ℕ → ℝ}
    (hb : ∀ j, |b j| ≤ C*r^(2*j)) (m : ℕ) :
    |stem q b (m+2) - 2*q^2 * stem q b (m+1) + q^4 * stem q b m| ≤
      C*(r^2+q^2)*r^(2*(m+1)) := by
  rw [stem_twice]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg q)]
  refine (add_le_add (hb _) (mul_le_mul_of_nonneg_left (hb _) (sq_nonneg q))).trans_eq ?_
  rw [show 2*(m+2) = 2*(m+1)+2 by omega, pow_add]
  ring

/-- Native step of the filter applied to the error envelope. -/
theorem filtered_bound {q r C : ℝ} {f : ℕ → ℝ}
    (hf : ∀ j, |f j| ≤ C*(1+(j:ℝ))*r^j) (t : ℕ) :
    |stencil q f t| ≤ C*r^t*((1+(t:ℝ)+4)*r^4 + 2*q^2*(1+t+2)*r^2 + q^4*(1+t)) := by
  unfold stencil
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  have h2 : 0 ≤ 2*q^2 := by positivity
  have h4 : 0 ≤ q^4 := by positivity
  rw [abs_mul (2*q^2), abs_of_nonneg h2, abs_mul (q^4), abs_of_nonneg h4]
  refine (add_le_add (add_le_add (hf _) (mul_le_mul_of_nonneg_left (hf _) h2))
    (mul_le_mul_of_nonneg_left (hf _) h4)).trans_eq ?_
  simp only [Nat.cast_add, Nat.cast_ofNat, pow_add]
  ring

end Virial.RandomMatching.Connected
