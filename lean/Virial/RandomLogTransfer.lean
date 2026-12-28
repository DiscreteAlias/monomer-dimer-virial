import Virial.RandomSquare

/-!
# Fixed logarithmic coefficients under the pairing law

The normalization is by the unconditioned pairing mean, on both spaces.
The threshold in n is allowed to depend on the coefficient index.
-/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching

def pairLog {n r : ℕ} (p : Pairing n r) (i : ℕ) : ℝ :=
  Real.log (pairRatio p i)

theorem pairLog_simple {n r : ℕ} {p : Pairing n r} (hp : SimplePair p) :
    pairLog p = logError r (pairGraph p) := by
  funext i
  unfold pairLog
  rw [pairRatio_simple hp]
  rfl

/-- Expectation under the uniform stub permutation. -/
def pairAvg {n r : ℕ} (f : Pairing n r → ℝ) : ℝ :=
  (∑ p, f p) / (Fintype.card (Pairing n r) : ℝ)

theorem pairCard_pos (n r : ℕ) : (0 : ℝ) < Fintype.card (Pairing n r) :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩)

variable {n r : ℕ}

theorem pairAvg_le_iff (f : Pairing n r → ℝ) (x : ℝ) :
    pairAvg f ≤ x ↔ ∑ p, f p ≤ Fintype.card (Pairing n r) * x := by
  rw [pairAvg, div_le_iff₀ (pairCard_pos n r), mul_comm x]

theorem pairAvg_mono {f g : Pairing n r → ℝ} (h : ∀ p, f p ≤ g p) :
    pairAvg f ≤ pairAvg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (pairCard_pos n r).le

@[simp] theorem pairAvg_const (n r : ℕ) (x : ℝ) :
    pairAvg (fun _ : Pairing n r => x) = x := by
  have h := (pairCard_pos n r).ne'
  rw [pairAvg, sum_const, card_univ, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ h]

theorem pairAvg_nonneg {f : Pairing n r → ℝ} (h : ∀ p, 0 ≤ f p) :
    0 ≤ pairAvg f :=
  div_nonneg (sum_nonneg fun i _ => h i) (pairCard_pos n r).le

theorem pairAvg_add (f g : Pairing n r → ℝ) :
    pairAvg (fun p => f p + g p) = pairAvg f + pairAvg g := by
  rw [pairAvg, sum_add_distrib, add_div, pairAvg, pairAvg]

theorem pairAvg_sub (f g : Pairing n r → ℝ) :
    pairAvg (fun p => f p - g p) = pairAvg f - pairAvg g := by
  rw [pairAvg, sum_sub_distrib, sub_div, pairAvg, pairAvg]

theorem pairAvg_mul (x : ℝ) (f : Pairing n r → ℝ) :
    pairAvg (fun p => x * f p) = x * pairAvg f := by
  rw [pairAvg, ← mul_sum, mul_div_assoc, pairAvg]

theorem pairAvg_sum {ι : Type*} (s : Finset ι) (f : ι → Pairing n r → ℝ) :
    pairAvg (fun p => ∑ i ∈ s, f i p) = ∑ i ∈ s, pairAvg (f i) := by
  unfold pairAvg
  rw [sum_comm, sum_div]

def PairLogBound (r : ℕ) : Prop :=
  ∀ j : ℕ, ∀ᶠ n : ℕ in atTop, pairAvg (fun p : Pairing n r =>
    |coeff n (pairLog p) j|) ≤ 9 * (10/11 : ℝ)^j

/-- The simplicity floor costs a factor independent of the order. -/
theorem simple_log_majorant (hr : 3 ≤ r) (h : PairLogBound r) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ∑ A ∈ graphs n r, (51/50 : ℝ)^j * |coeff n (logError r A) j| ≤
        (graphs n r).card * (9 * Real.exp (2*(r:ℝ)^2) * (51/55)^j) := by
  filter_upwards [h j, eventually_ge_atTop (4*r)] with n hm hn
  have hs := PairSwitch.simplicity_exp_bound (by omega : 0 < r) hn
  have ht := mean_transfer (Real.exp_pos _) hs
    (fun A => |coeff n (logError r A) j|) (fun p => |coeff n (pairLog p) j|)
    (fun p hp => congrArg (fun f => |coeff n f j|) (pairLog_simple hp).symm)
    (fun p => abs_nonneg _) (by positivity : (0:ℝ) ≤ 9 * (10/11 : ℝ)^j)
    ((pairAvg_le_iff _ _).mp hm)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ (51/50 : ℝ)^j)).trans_eq ?_
  rw [Real.exp_neg, div_inv_eq_mul, show (51/55:ℝ) = 51/50 * (10/11) by norm_num,
    mul_pow (51/50 : ℝ) (10/11)]
  ring

theorem logMoments_of_pairing (hr : 3 ≤ r) (h : PairLogBound r) :
    LogMoments r (51/50) := by
  exact ⟨fun j => 9 * Real.exp (2*(r:ℝ)^2) * (51/55)^j,
    fun _ => by positivity,
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(51/55:ℝ)‖ < 1)).mul_left _,
    simple_log_majorant hr h⟩

end Virial.RandomMatching
