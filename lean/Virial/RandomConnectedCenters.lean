import Virial.RandomConnectedBalance

/-!
# The two stationary path sums on a regular query

There are i two-edge stars before the change. Afterwards there are i
isolated pairs and one i-cycle. A proper nonempty subpath on that cycle
has length from 1 through m, with m + 1 the shorter of the two lengths.
The formulas count paths in both directions divided by two.
-/
noncomputable section
open Finset
namespace Virial.RandomMatching.Connected

def starMass (q : ℝ) :=
  2 * (q-1) * q / q + q^2 / q^2

def cycleMass (q : ℝ) (m : ℕ) :=
  q^2/q + (q-1)^2 * ∑ t ∈ range m, (q⁻¹)^(t+1)

theorem mass_difference {q : ℝ} (hq : 1 < q) (m : ℕ) :
    cycleMass q m - starMass q = -(q-1) * (q⁻¹)^m := by
  have hn : q ≠ 0 := by linarith
  induction m with
  | zero =>
    simp only [cycleMass,starMass,range_zero,sum_empty,pow_zero]
    field_simp
    ring
  | succ m ih =>
    unfold cycleMass at *
    rw [sum_range_succ, mul_add]
    rw [show q^2 / q + ((q-1)^2 * ∑ t ∈ range m, (q⁻¹)^(t+1) +
        (q-1)^2 * (q⁻¹)^(m+1)) - starMass q =
        (q^2/q + (q-1)^2 * ∑ t ∈ range m, (q⁻¹)^(t+1) - starMass q) +
        (q-1)^2 * (q⁻¹)^(m+1) by ring,ih,pow_succ q⁻¹ m]
    field_simp
    ring

/-- b is 2^j/n, so a fixed terminal-pair path costs b/6 times
the rescaling for the number of frozen edges. -/
def oldCenter (i : ℕ) (b : ℝ) := (i:ℝ)*b/6 * starMass 2

def newCenter (i m : ℕ) (b : ℝ) := (i:ℝ)*b/6 * cycleMass 2 m

theorem center_gap (i m : ℕ) (b : ℝ) :
    newCenter i m b - oldCenter i b = -((i:ℝ)*b/6) * (2⁻¹:ℝ)^m := by
  unfold oldCenter newCenter
  rw [← mul_sub,mass_difference (by norm_num : (1:ℝ) < 2)]
  ring

theorem gap_bound {i m : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (hw : b ≤ ((2:ℝ)^m)^2) :
    (newCenter i m b - oldCenter i b)^2 ≤ (i:ℝ)^2 * b := by
  rw [center_gap,neg_sq,inv_pow,mul_pow,inv_pow,← div_eq_mul_inv]
  rw [div_le_iff₀ (by positivity : (0:ℝ) < ((2:ℝ)^m)^2)]
  calc
    _ ≤ (i:ℝ)^2 * b * b := by
      rw [div_pow,mul_pow]
      nlinarith only [mul_nonneg (sq_nonneg (i:ℝ)) (sq_nonneg b)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)

/-- Geometric error budget from a ceiling at n times a squared power. -/
theorem length_budget {i j n h : ℕ} (hn : 0 < n)
    (hi : h < i) (hj : h < j) (hl : (2:ℝ)^j ≤ n * ((2:ℝ)^h)^2) :
    (2:ℝ)^j / n ≤ ((2:ℝ)^(min i j - 1))^2 := by
  rw [div_le_iff₀ (by positivity : (0:ℝ) < n),mul_comm _ (n:ℝ)]
  have hh : h ≤ min i j - 1 := by omega
  exact hl.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hh) 2) (by positivity))

end Virial.RandomMatching.Connected
