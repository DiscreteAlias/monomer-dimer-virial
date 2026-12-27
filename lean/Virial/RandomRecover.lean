import Virial.RandomLoop

/-!
# Finite triangular recovery

The column of index s is the transform of the pairing mean multiplied
by the normalized Newton basis vector of index s.
-/

noncomputable section
open Finset
open PowerSeries (C X)
namespace Virial.RandomMatching

def recoverSeries (n r : ℕ) (m : ℕ → ℝ) : PowerSeries ℝ :=
  ∑ i ∈ range (n+1), C (m i) * (loopA n r * loopT r ^ i)

def recoverMean (n r : ℕ) : PowerSeries ℝ :=
  recoverSeries n r (pairingMean n r)

def recoverColumn (n r s : ℕ) : PowerSeries ℝ :=
  recoverSeries n r (fun i => pairingMean n r i * B n s i)

def recoverT (n r s k : ℕ) : ℝ :=
  PowerSeries.coeff k (recoverColumn n r s)

def recoverP (r : ℕ) : PowerSeries ℝ :=
  C (r : ℝ) * X * (1 + X)⁻¹

theorem recoverColumn_zero (n r : ℕ) : recoverColumn n r 0 = recoverMean n r := by
  simp [recoverColumn, recoverMean, B]

theorem recoverSeries_eq (n r : ℕ) (m : ℕ → ℝ) :
    recoverSeries n r m = loopA n r * ∑ i ∈ range (n+1), C (m i) * loopT r ^ i := by
  rw [recoverSeries, mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem recoverSeries_coeff (n r k : ℕ) (m : ℕ → ℝ) :
    PowerSeries.coeff k (recoverSeries n r m) =
      ∑ i ∈ range (n+1), m i * PowerSeries.coeff k (loopA n r * loopT r ^ i) := by
  simp only [recoverSeries, map_sum, PowerSeries.coeff_C_mul]

variable {n r k s i : ℕ}

theorem recover_term_zero (n r : ℕ) (h : k < i) :
    PowerSeries.coeff k (loopA n r * loopT r ^ i) = 0 := by
  rw [loopT, mul_pow, mul_left_comm, PowerSeries.coeff_X_pow_mul', if_neg (not_le.mpr h)]

theorem recover_term_self (n r i : ℕ) :
    PowerSeries.coeff i (loopA n r * loopT r ^ i) = 1 := by
  rw [loopT, mul_pow, mul_left_comm, PowerSeries.coeff_X_pow_mul',
    if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [loopA, PowerSeries.constantCoeff_inv]

theorem recoverT_zero_of_lt (n r : ℕ) (h : k < s) : recoverT n r s k = 0 := by
  rw [recoverT, recoverColumn, recoverSeries_coeff]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : i < s
  · simp [B, Nat.choose_eq_zero_of_lt hi]
  · rw [recover_term_zero n r (by omega : k < i), mul_zero]

theorem recoverT_self (r : ℕ) (hs : s ≤ n) :
    recoverT n r s s = pairingMean n r s / n.choose s := by
  rw [recoverT, recoverColumn, recoverSeries_coeff, sum_eq_single_of_mem s
    (mem_range_succ_iff.mpr hs), recover_term_self]
  · simp [B, div_eq_mul_inv]
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with hl | hl
    · simp [B, Nat.choose_eq_zero_of_lt hl]
    · rw [recover_term_zero n r hl, mul_zero]

theorem recoverT_pos (hr : 0 < r) (hs : s ≤ n) : 0 < recoverT n r s s := by
  rw [recoverT_self r hs]
  exact div_pos (pairingMean_pos hr hs) (Nat.cast_pos.mpr (Nat.choose_pos hs))

/-- An arbitrary count sequence enters only through its ratio to the pairing mean. -/
theorem recover_triangular (hr : 0 < r) (hk : k ≤ n) (m : ℕ → ℝ) :
    PowerSeries.coeff k (recoverSeries n r m) =
      ∑ s ∈ range (k+1), coeff n (fun i => m i / pairingMean n r i) s * recoverT n r s k := by
  let F := fun i => m i / pairingMean n r i
  calc
    _ = ∑ s ∈ range (n+1), coeff n F s * recoverT n r s k := by
      simp only [recoverT, recoverColumn, recoverSeries_coeff, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      have hin := mem_range_succ_iff.mp hi
      have hm : m i = F i * pairingMean n r i :=
        (div_mul_cancel₀ _ (pairingMean_pos hr hin).ne').symm
      conv_lhs => rw [hm, newton_reconstruction hin F, sum_mul, sum_mul]
      refine sum_congr rfl fun s _ => ?_
      ring
    _ = _ := by
      symm
      refine sum_subset (range_mono (Nat.succ_le_succ hk)) ?_
      intro s _ hs
      have h : k < s := by rw [mem_range] at hs; omega
      rw [recoverT_zero_of_lt n r h, mul_zero]

/-- Specialization to the loop identity on a labelled stub permutation. -/
theorem recover_pair (hr : 0 < r) (p : Pairing n r) (hk : k ≤ n)
    (h : PowerSeries.mk (loopCoeff p) = loopA n r *
      ∑ i ∈ range (n+1), C (stubCount p i : ℝ) * loopT r ^ i) :
    loopCoeff p k = ∑ s ∈ range (k+1), coeff n (pairRatio p) s * recoverT n r s k := by
  have e := recover_triangular hr hk (fun i => (stubCount p i : ℝ))
  rw [recoverSeries_eq, ← h, PowerSeries.coeff_mk] at e
  exact e

end Virial.RandomMatching
