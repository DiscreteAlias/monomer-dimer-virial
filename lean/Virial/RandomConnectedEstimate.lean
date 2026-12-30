import Virial.RandomConnectedReadings
import Virial.RandomConnectedDefects
import Virial.RandomConnectedCenters

/-!
# From local cycle extension sums to a quantitative net-jump bound

The two enumeration inequalities in ReadingBound are hypotheses.
They concern one residual pairing at a time. In particular they are
independent of which coupling realizes its conditional law.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

variable {n r m : ℕ} {P : Law (Pairing n r)} {A : ℝ}


variable {a : Prescription n r} {U s : EdgeSet n r} {w p : Pairing n r}
  {i j : Fin m} {C b : ℝ} {k : ℕ}

/-- Bounds for the single and double extension sums of a fixed list.
No division by its probability is needed. -/
structure ReadingBound (P : Law (Pairing n r)) (a : Prescription n r)
    (U : EdgeSet n r) (j : Fin m) (c B : ℝ) : Prop where
  first : (extensions P a U j - prob P a * c)^2 ≤ (prob P a)^2 * B
  pairs : prob P a * doubleExtensions P a U j ≤
    (extensions P a U j)^2 + (prob P a)^2 * B

theorem ReadingBound.square {c d B : ℝ} (h : ReadingBound P a U j c B)
    (hP : Blocks P A) (ha : 0 < prob P a) :
    squareCost P a U j d ≤ 3*B + 2*(c-d)^2 := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
  rw [sq (prob P a),mul_assoc, square_reading hP]
  have ht := sq_nonneg (extensions P a U j - prob P a * c - prob P a * (c-d))
  unfold centeredBill
  nlinarith only [h.pairs,h.first,ht]

/-- A defect carries an exponential weight, averaged over the true query. -/
def allowance (s : EdgeSet n r) (w p : Pairing n r) (b C : ℝ) :=
  C * (b + defectCharge s (s.image w) p * (1+b)^2)

def Enumerated (P : Law (Pairing n r)) (w : Pairing n r) (s : EdgeSet n r)
    (i j : Fin m) (b C : ℝ) :=
  ∀ p : Pairing n r, 0 < P.mass p →
    ReadingBound P (recordPairs w s p) (queried w s p) j
      (oldCenter (lengthOf i) b) (allowance s w p b C) ∧
    ReadingBound P (rewiredPairs w s p) (queried w s p) j
      (newCenter (lengthOf i) (min (lengthOf i) (lengthOf j) - 1) b +
        if j = i then 1 else 0) (allowance s w p b C)

theorem local_estimate (hP : Blocks P A) (hp : 0 < P.mass p)
    (ha : 0 < prob P (word w s)) (he : Enumerated P w s i j b C)
    (hb : 0 ≤ b) (hw : b ≤ ((2:ℝ)^(min (lengthOf i) (lengthOf j) - 1))^2) :
    refreshed P (recordPairs w s p) (fun q => jump i j (word w s) q ^ 2) ≤
      12 * allowance s w p b C + 4 * (lengthOf i:ℝ)^2 * b := by
  obtain ⟨h0,h1⟩ := he p hp
  have hu := prob_record_pos hp w s
  have hv := hu
  rw [transport_probability hP hp ha] at hv
  let c := oldCenter (lengthOf i) b
  refine (local_second hP hp ha i j c).trans ?_
  have hl := h0.square (d := c) hP hu
  have hr := h1.square (d := c + if j = i then 1 else 0) hP hv
  rw [add_sub_add_right_eq_sub] at hr
  dsimp only [c] at hr hl ⊢
  rw [sub_self] at hl
  linarith [gap_bound (i := lengthOf i) hb hw]

theorem allowance_bound (hP : Blocks P A) (hn : 0 < n) (hA : 0 ≤ A)
    (hk : A * k ≤ (n:ℝ)) (hs : s.card ≤ k)
    (hsmall : 30 * k * hitRate n r k A ≤ 1)
    (hc : 0 ≤ C) (hb : 1 ≤ n*b) (hu : b ≤ n) (hb0 : 0 ≤ b) (w : Pairing n r) :
    expectation P (fun p => allowance s w p b C) ≤
      C * (1 + 240 * k * (A * (((k+k)*r:ℕ):ℝ))) * b := by
  have hx := defect_bound hP hn hA hk hsmall hs
    (show (s.image w).card ≤ k from card_image_le.trans hs)
  have hsq : (1+b)^2 ≤ 4*n*b := by
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    nlinarith only [hb,mul_le_mul_of_nonneg_right hn' hb0,mul_le_mul_of_nonneg_right hu hb0]
  have he : expectation P (fun p => allowance s w p b C) =
      C * (b + expectation P (defectCharge s (s.image w)) * (1+b)^2) := by
    have hb' : expectation P (fun _ => b) = b := by
      simp only [expectation,← sum_mul,Lift.total,one_mul]
    calc
      _ = C * (expectation P (fun _ => b) +
          expectation P (defectCharge s (s.image w)) * (1+b)^2) := by
        simp only [expectation,allowance,sum_mul,mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [hb']
  rw [he]
  have hf : 0 ≤ hitRate n r k A := by unfold hitRate; positivity
  have ht := mul_le_mul hx hsq (sq_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left (show b + _ ≤ b + _ from add_le_add le_rfl ht) hc).trans_eq ?_
  unfold hitRate
  field_simp
  ring

/-- The remaining hypotheses are enumeration on the two fixed assignments.
All conditioning, diagonal removal and averaging of defects are internal. -/
theorem jump_estimate (hP : Blocks P A) (hn : 0 < n) (hA : 0 ≤ A)
    (hk : A * k ≤ (n:ℝ)) (hs : s.card ≤ k)
    (hsmall : 30 * k * hitRate n r k A ≤ 1)
    (ha : 0 < prob P (word w s)) (he : Enumerated P w s i j b C)
    (hc : 0 ≤ C) (hb : 1 ≤ n*b) (hu : b ≤ n) (hb0 : 0 ≤ b)
    (hw : b ≤ ((2:ℝ)^(min (lengthOf i) (lengthOf j) - 1))^2) :
    expectation P (fun q => jump i j (word w s) q ^ 2) ≤
      (12*C*(1 + 240*k*(A * (((k+k)*r:ℕ):ℝ))) + 4*(lengthOf i:ℝ)^2) * b := by
  rw [← transcript_tower hP w s (fun q => jump i j (word w s) q ^ 2)]
  have hx := allowance_bound hP hn hA hk hs hsmall hc hb hu hb0 w
  have hc' : expectation P (fun _ => 4*(lengthOf i:ℝ)^2*b) = 4*(lengthOf i:ℝ)^2*b := by
    simp only [expectation,← sum_mul,Lift.total,one_mul]
  refine le_trans (b := 12 * expectation P (fun p => allowance s w p b C) +
      expectation P (fun _ => 4*(lengthOf i:ℝ)^2*b)) ?_ (by rw [hc']; linarith)
  simp only [expectation,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rcases (P.nonneg p).eq_or_lt with hz|hp
  · simp [← hz]
  rw [mul_left_comm (12:ℝ),← mul_add]
  exact mul_le_mul_of_nonneg_left (local_estimate hP hp ha he hb0 hw) hp.le

end Virial.RandomMatching.Connected
