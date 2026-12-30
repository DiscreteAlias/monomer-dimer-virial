import Virial.RandomConnectedPieces
import Virial.RandomConnectedTaylor

/-!
# Averaged signed Taylor remainder for a forced cycle

The test may depend on the original state. The same test must be used
at both endpoints of each comparison. Short coordinates can be omitted
by taking their weights to be zero.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

variable {n r m : ℕ} {P : Law (Pairing n r)} {A : ℝ}

variable {i : Fin m} {a : Prescription n r} {B : ℝ}

def remainder (i : Fin m) (a : Prescription n r)
    (f : Pairing n r → (Fin m → ℕ) → ℝ) (p : Pairing n r) : ℝ :=
  |f p (death (Lift.counts (force a p) m) i) - f p (Lift.counts p m) -
    ∑ j, jump i j a p * diff (f p) j (Lift.counts p m)|

theorem remainder_bound (ha : a ∈ words n r i)
    (f : Pairing n r → (Fin m → ℕ) → ℝ) (c : Fin m → ℝ)
    (hc : ∀ j, 0 ≤ c j) (hB : 0 ≤ B)
    (h : ∀ p z j l, |diff (diff (f p) j) l z| ≤ B * c j * c l) :
    expectation P (remainder i a f) ≤ B * ((m:ℝ) *
      ∑ j, (c j)^2 * expectation P (fun p => jump i j a p ^ 2)) := by
  let z := fun j p => |jump i j a p| * c j
  have hm := moment_sum P z
  rw [Fintype.card_fin] at hm
  have he (j : Fin m) : expectation P (fun p => (z j p)^2) =
      (c j)^2 * expectation P (fun p => jump i j a p ^ 2) := by
    simp only [expectation,z,mul_pow,sq_abs,mul_sum]
    exact sum_congr rfl fun p _ => by ring
  simp_rw [he] at hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm hB)
  unfold expectation
  rw [mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [mul_left_comm B]
  apply mul_le_mul_of_nonneg_left _ (P.nonneg p)
  have ht := signed_taylor (f p) c (Lift.counts p m)
    (death (Lift.counts (force a p) m) i) hc hB (h p)
  rw [spanCost_sum] at ht
  simpa only [remainder,z,jump_death ha] using ht

def jumpBudget (r k : ℕ) (A C : ℝ) (i : Fin m) (b : ℝ) :=
  (12*C*(1 + 240*k*(A * (((k+k)*r:ℕ):ℝ))) + 4*(lengthOf i:ℝ)^2) * b

/-- A finite window, with enumeration requested only on active coordinates
and for physically feasible planted cycles of the indicated length. -/
theorem averaged_remainder {C : ℝ} {k : ℕ} (hP : Blocks P A)
    (hn : 0 < n) (hA : 0 ≤ A) (hk : A * k ≤ (n:ℝ)) (hi : lengthOf i ≤ k)
    (hsmall : 30 * k * hitRate n r k A ≤ 1) (hC : 0 ≤ C)
    (f : Pairing n r → (Fin m → ℕ) → ℝ) (c b : Fin m → ℝ)
    (hc : ∀ j, 0 ≤ c j) (hB : 0 ≤ B)
    (h : ∀ p z j l, |diff (diff (f p) j) l z| ≤ B * c j * c l)
    (hw : ∀ j, c j ≠ 0 → 1 ≤ n*b j ∧ b j ≤ n ∧ 0 ≤ b j ∧
      b j ≤ ((2:ℝ)^(min (lengthOf i) (lengthOf j) - 1))^2)
    (he : ∀ (w : Pairing n r) (s : EdgeSet n r), s ∈ circuits w (lengthOf i) →
      0 < prob P (word w s) → ∀ j, c j ≠ 0 → Enumerated P w s i j (b j) C) :
    (∑ a ∈ words n r i, prob P a * expectation P (remainder i a f)) ≤
      Lift.mean P i * (B * ((m:ℝ) * ∑ j, (c j)^2 * jumpBudget r k A C i (b j))) := by
  rw [Lift.mean,sum_mul]
  refine sum_le_sum fun a ha => ?_
  rcases (Lift.nonneg P a).eq_or_lt with hz|hp
  · rw [← hz,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ hp.le
  refine (remainder_bound ha f c hc hB h).trans ?_
  apply mul_le_mul_of_nonneg_left _ hB
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine sum_le_sum fun j _ => ?_
  by_cases hz : c j = 0
  · simp [hz]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  obtain ⟨hb,hu,hb0,ht⟩ := hw j hz
  obtain ⟨w,s,hs,rfl⟩ := mem_circuitPatterns.mp ha
  change s ∈ circuits w (lengthOf i) at hs
  have hcard := (mem_circuits.mp hs).1.le.trans hi
  exact jump_estimate hP hn hA hk hcard hsmall hp (he w s hs hp j hz) hC hb hu hb0 ht

end Virial.RandomMatching.Connected
