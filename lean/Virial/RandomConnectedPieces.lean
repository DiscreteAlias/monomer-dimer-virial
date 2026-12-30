import Virial.RandomConnectedEstimate

/-!
# Bounding a local reading by centered subcounts

No independence is needed across path types. The number of types enters
as a single factor in the elementary finite sum inequality.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

variable {n r m : ℕ} {P : Law (Pairing n r)} {A : ℝ}

variable {X I : Type} [Fintype X] [Fintype I]

theorem sum_sq_bound (z : I → ℝ) :
    (∑ i, z i)^2 ≤ (Fintype.card I:ℝ) * ∑ i, (z i)^2 := by
  simpa using (Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) z)

theorem moment_sum (Q : Law X) (z : I → X → ℝ) :
    expectation Q (fun p => (∑ i, z i p)^2) ≤
      (Fintype.card I:ℝ) * ∑ i, expectation Q (fun p => (z i p)^2) := by
  unfold expectation
  conv_rhs => rw [sum_comm,mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [← mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (sum_sq_bound fun i => z i p) (Q.nonneg p)

variable {a : Prescription n r} {U : EdgeSet n r} {j : Fin m} {c B : ℝ}

theorem bill_decomposition (P : Law (Pairing n r)) (a : Prescription n r)
    (U : EdgeSet n r) (j : Fin m) (c : ℝ) :
    prob P a * centeredBill P a U j c =
      (extensions P a U j - prob P a * c)^2 +
      (prob P a * doubleExtensions P a U j - (extensions P a U j)^2) := by
  unfold centeredBill
  ring

theorem ReadingBound.of_square (hP : Blocks P A) (ha : 0 < prob P a)
    (h : squareCost P a U j c ≤ B) : ReadingBound P a U j c B := by
  have h0 (d : ℝ) : 0 ≤ prob P a * centeredBill P a U j d := by
    rw [← square_reading hP]
    refine mul_nonneg ha.le (mul_nonneg ha.le ?_)
    exact sum_nonneg fun p _ => mul_nonneg (P.nonneg p) (sq_nonneg _)
  have hv := h0 (extensions P a U j / prob P a)
  rw [bill_decomposition, mul_div_cancel₀ _ ha.ne',sub_self,zero_pow (by decide : 2 ≠ 0),
    zero_add] at hv
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg (prob P a))
  rw [sq (prob P a),mul_assoc,square_reading hP,bill_decomposition] at hh
  constructor
  · nlinarith only [hh,hv]
  · nlinarith only [hh,sq_nonneg (extensions P a U j - prob P a * c)]

/-- Contributions may include a remainder counting multi-excursion cycles.
The dissection is only required on feasible completions of this list. -/
theorem ReadingBound.of_pieces (hP : Blocks P A) (ha : 0 < prob P a)
    (z : I → Pairing n r → ℝ) (d e : I → ℝ)
    (hs : ∀ p, Fits a p → touching U j p - c = ∑ i, (z i p - d i))
    (he : ∀ i, refreshed P a (fun p => (z i p - d i)^2) ≤ e i)
    (hb : (Fintype.card I:ℝ) * ∑ i, e i ≤ B) : ReadingBound P a U j c B := by
  apply ReadingBound.of_square hP ha
  have hm := moment_sum P (fun i p => z i (force a p) - d i)
  have ht : squareCost P a U j c =
      expectation P (fun p => (∑ i, (z i (force a p) - d i))^2) := by
    unfold squareCost refreshed expectation
    refine sum_congr rfl fun p _ => ?_
    obtain ⟨w,_,hw⟩ := witness_of_prob ha
    dsimp only
    rw [hs _ (force_fits a (consistent_of_fits hw) p)]
  rw [ht]
  exact hm.trans ((mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => he i)
    (by positivity : (0:ℝ) ≤ Fintype.card I)).trans hb)

end Virial.RandomMatching.Connected
