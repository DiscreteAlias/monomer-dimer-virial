import Virial.RandomNoiseMask

/-! Covariance of two local survival indicators under deletion without
replacement. Supports of size one or two suffice for block and turn counts. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {n r : ℕ} {a : ℝ}

def marks (n r : ℕ) {a : ℝ} (ha : 0 ≤ a) :=
  deletions n r _ (removed_le n r ha)

def bit (s D : EdgeSet n r) : ℝ := if Disjoint D s then 1 else 0

def fluct (a : ℝ) (s D : EdgeSet n r) : ℝ := bit s D - a^s.card

theorem bit_mean (ha : 0 ≤ a) (s : EdgeSet n r) :
    expectation (marks n r ha) (bit s) = chance (n*r) (removed n r a) s.card := by
  rw [← safe_probability (removed_le n r ha),exp_eq]
  apply congrArg (expectation (marks n r ha))
  funext D
  by_cases h : Disjoint D s <;> simp [safe,bit,h]

theorem fluct_bound (ha : 0 ≤ a) (hu : a ≤ 1) (s D : EdgeSet n r) :
    |fluct a s D| ≤ 1 := by
  have h := pow_le_one₀ ha hu (n := s.card)
  unfold fluct bit
  rw [abs_le]
  split <;> constructor <;> linarith [pow_nonneg ha s.card]

theorem disjoint_mean (ha : 0 ≤ a) (hu : a ≤ 1) (hr : 3 ≤ r) (hn : 4 ≤ n)
    {s t : EdgeSet n r} (hs : s.card ≤ 2) (ht : t.card ≤ 2) (hd : Disjoint s t) :
    expectation (marks n r ha) (fun D => fluct a s D * fluct a t D) ≤ 40/(n:ℝ) := by
  let P := marks n r ha
  have he : expectation P (fun D => fluct a s D * fluct a t D) =
      expectation P (bit (s ∪ t)) - expectation P (bit s) * a^t.card -
      expectation P (bit t) * a^s.card + a^(s.card+t.card) := by
    have he (D) : bit (s ∪ t) D = bit s D * bit t D := by
      by_cases hx : Disjoint D s <;> by_cases hy : Disjoint D t <;>
        simp [bit,Finset.disjoint_union_right,hx,hy]
    have ht' : a^(s.card+t.card) = ∑ D, P.mass D * a^(s.card+t.card) := by
      rw [← sum_mul,Lift.total,one_mul]
    rw [expectation,expectation,expectation,expectation,ht',sum_mul,sum_mul,← sum_sub_distrib,
      ← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun D _ => ?_
    rw [he,fluct,fluct,pow_add]; ring
  unfold P at he
  rw [he,bit_mean,bit_mean,bit_mean,card_union_of_disjoint hd]
  have h₁ := (abs_le.mp (chance_error ha hu hr hn (j := s.card+t.card) (by omega))).2
  have h₂ := (abs_le.mp (chance_error ha hu hr hn (j := s.card) (by omega)))
  have h₃ := (abs_le.mp (chance_error ha hu hr hn (j := t.card) (by omega))).1
  have h₄ : (s.card:ℝ) ≤ 2 := by exact_mod_cast hs
  have h₅ : (t.card:ℝ) ≤ 2 := by exact_mod_cast ht
  have h₆ := mul_le_mul_of_nonneg_right h₂.1 (pow_nonneg ha t.card)
  have h₇ := mul_le_mul_of_nonneg_right h₃ (pow_nonneg ha s.card)
  rw [pow_add] at h₁ ⊢
  push_cast at h₁
  have hx : 0 ≤ 5/(n:ℝ) := by positivity
  have hy : (40:ℝ)/n = 8*(5/n) := by ring
  rw [hy]
  linarith [mul_le_mul_of_nonneg_right h₄ hx,mul_le_mul_of_nonneg_right h₅ hx,
    mul_le_mul_of_nonneg_left (pow_le_one₀ ha hu (n := t.card))
      (mul_nonneg (Nat.cast_nonneg s.card) hx),
    mul_le_mul_of_nonneg_left (pow_le_one₀ ha hu (n := s.card))
      (mul_nonneg (Nat.cast_nonneg t.card) hx)]

theorem cross_mean (ha : 0 ≤ a) (hu : a ≤ 1) (s t : EdgeSet n r) :
    expectation (marks n r ha) (fun D => fluct a s D * fluct a t D) ≤ 1 := by
  apply avg_le
  intro D _
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_one₀ (fluct_bound ha hu _ _) (abs_nonneg _) (fluct_bound ha hu _ _)

end Virial.RandomMatching.Inverse.Noise
