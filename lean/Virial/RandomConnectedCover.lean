import Virial.RandomConnectedSearch

/-!
# Costs of pairs of occurrences, by successive finite covers

The first cover pays for the entire second search, including its frozen
part. A cover can include zero-hit scripts for those terms. Overlaps and
the diagonal are allowed and pay their own conditional prices.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

variable {n r m : ℕ} {P : Law (Pairing n r)} {A : ℝ}

namespace Search

variable {a : Prescription n r} {k : ℕ} {B : ℝ} {z : Pairing n r → ℝ}

/-- A weighted cover by adaptive searches. Its conditions are combinatorial
and scalar. The definition contains no graph law or moment inequalities. -/
def Cover (A : ℝ) (k : ℕ) (a : Prescription n r) (z : Pairing n r → ℝ) (B : ℝ) :=
  ∃ (N : ℕ) (e : Fin N → Pairing n r → ℝ) (w : Fin N → ℝ) (d t : Fin N → ℕ),
    (∀ i, 0 ≤ w i) ∧ (∀ i, Script A k (e i) a (d i) (t i)) ∧
    (∀ p, Fits a p → z p ≤ ∑ i, w i * e i p) ∧
    (∑ i, w i * ((d i:ℝ) * (A*k/n))^(t i)) ≤ B

theorem cover_bound (hP : Blocks P A) (hn : 0 < n) (hA : 0 ≤ A)
    (h : Cover A k a z B) : restricted P a z ≤ prob P a * B := by
  obtain ⟨N,e,w,d,t,hw,hs,hz,hb⟩ := h
  calc
    _ ≤ ∑ i, w i * restricted P a (e i) := by
      simp only [restricted,expectation,mul_sum]
      conv_rhs => rw [sum_comm]
      refine sum_le_sum fun p _ => ?_
      by_cases h : Fits a p
      · refine (mul_le_mul_of_nonneg_left (show present a p * z p ≤ ∑ i, w i * e i p
          by simpa [present,h] using hz p h) (P.nonneg p)).trans_eq ?_
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by simp [present,h]; ring
      · simp [present,h]
    _ ≤ ∑ i, w i * (prob P a * ((d i:ℝ) * (A*k/n))^(t i)) := by
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (script_mass hP hn hA (hs i)) (hw i)
    _ ≤ _ := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb (Lift.nonneg P a))
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring

def tally (W : Finset (Prescription n r)) (p : Pairing n r) :=
  ∑ b ∈ W, present b p

theorem refresh_eq (hP : Blocks P A) (a : Prescription n r) (z : Pairing n r → ℝ) :
    restricted P a z = prob P a * refreshed P a z := by
  unfold refreshed
  rw [← force_condition hP]
  simp only [restricted,present,ite_mul,one_mul,zero_mul]

theorem paired_bound (hP : Blocks P A) (hn : 0 < n) (hA : 0 ≤ A)
    (W : Finset (Prescription n r)) (c : Prescription n r → ℝ)
    (h1 : Cover A k a (fun p => ∑ b ∈ W, present b p * c b) B)
    (h2 : ∀ b ∈ W, 0 < prob P (a ++ b) → Cover A k (a ++ b) z (c b)) :
    restricted P a (fun p => tally W p * z p) ≤ prob P a * B := by
  have he : restricted P a (fun p => tally W p * z p) =
      ∑ b ∈ W, restricted P (a ++ b) z := by
    simp only [restricted,expectation,tally,present_join,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  have hf : (∑ b ∈ W, prob P (a ++ b) * c b) =
      restricted P a (fun p => ∑ b ∈ W, present b p * c b) := by
    change (∑ b ∈ W, expectation P (present (a ++ b)) * c b) = _
    simp only [restricted,expectation,present_join,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  rw [he]
  refine le_trans ?_ (hf.le.trans (cover_bound hP hn hA h1))
  refine sum_le_sum fun b hb => ?_
  rcases (Lift.nonneg P (a ++ b)).eq_or_lt with hz|hp
  · rw [refresh_eq hP,← hz,zero_mul,zero_mul]
  exact cover_bound hP hn hA (h2 b hb hp)

theorem tally_second (hP : Blocks P A) (hn : 0 < n) (hA : 0 ≤ A)
    (ha : 0 < prob P a) (W : Finset (Prescription n r)) (c : Prescription n r → ℝ)
    (h1 : Cover A k a (fun p => ∑ b ∈ W, present b p * c b) B)
    (h2 : ∀ b ∈ W, 0 < prob P (a ++ b) → Cover A k (a ++ b) (tally W) (c b)) :
    refreshed P a (fun p => (tally W p)^2) ≤ B := by
  have hh := paired_bound hP hn hA W c h1 h2
  rw [refresh_eq hP] at hh
  simpa only [sq] using le_of_mul_le_mul_left hh ha

end Search

end Virial.RandomMatching.Connected
