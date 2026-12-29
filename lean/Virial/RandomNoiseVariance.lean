import Virial.RandomNoiseCovariance

/-! A second moment for a family of tests with bounded local dependence.
The family can be transported by any initial pairing. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {n r : ℕ} {a C : ℝ} {I : Type}

def deviation (s : Finset I) (U : I → EdgeSet n r) (a : ℝ) (D : EdgeSet n r) :=
  ∑ i ∈ s, fluct a (U i) D

structure LocalFamily (s : Finset I) (U : I → EdgeSet n r) (C : ℝ) : Prop where
  card : (s.card:ℝ) ≤ C*n
  size : ∀ i ∈ s, (U i).card ≤ 2
  contact : ∀ i ∈ s, ((s.filter fun j => ¬ Disjoint (U i) (U j)).card:ℝ) ≤ C

variable {s : Finset I} {U : I → EdgeSet n r}

theorem second_moment (ha : 0 ≤ a) (hu : a ≤ 1) (hr : 3 ≤ r) (hn : 4 ≤ n)
    (hc : 0 ≤ C) (H : LocalFamily s U C) :
    expectation (marks n r ha) (fun D => deviation s U a D ^ 2) ≤ 41*C^2*n := by
  let P := marks n r ha
  let B := fun i j => expectation P (fun D => fluct a (U i) D * fluct a (U j) D)
  have he : expectation P (fun D => deviation s U a D ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, B i j := by
    simp only [expectation,deviation,B,sq,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by rw [mul_comm (fluct _ _ _) (fluct _ _ _)]
  rw [he]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h (i : I) (hi : i ∈ s) : ∑ j ∈ s, B i j ≤ 41*C := by
    refine le_trans (b := ∑ j ∈ s, ((if ¬ Disjoint (U i) (U j) then (1:ℝ) else 0)
      + 40/n)) ?_ ?_
    · refine sum_le_sum fun j hj => ?_
      split
      · exact (cross_mean ha hu _ _).trans (le_add_of_nonneg_right (by positivity))
      · next he' =>
        rw [zero_add]
        exact disjoint_mean ha hu hr hn (H.size i hi) (H.size j hj) (not_not.mp he')
    · rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
      have ht : (s.card:ℝ)*(40/n) ≤ C*40 := by
        rw [← mul_div_assoc,div_le_iff₀ hn']
        linarith [H.card]
      linarith [H.contact i hi]
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_right H.card hc]

theorem deviation_probability (ha : 0 ≤ a) (hu : a ≤ 1) (hr : 3 ≤ r) (hn : 4 ≤ n)
    (hc : 0 ≤ C) (H : LocalFamily s U C) {z : ℝ} (hz : 0 < z) :
    eventMass (marks n r ha) {D | z < |deviation s U a D|} ≤ 41*C^2*n/z^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hz),eventMass,tsum_fintype,sum_mul]
  refine le_trans (sum_le_sum ?_) (second_moment ha hu hr hn hc H)
  intro D _
  by_cases h : D ∈ {D | z < |deviation s U a D|}
  · rw [Set.indicator_of_mem h]
    apply mul_le_mul_of_nonneg_left _ (Law.nonneg _ _)
    have hx : z < |deviation s U a D| := h
    exact (pow_le_pow_left₀ hz.le hx.le 2).trans_eq (sq_abs _)
  · rw [Set.indicator_of_notMem h,zero_mul]
    exact mul_nonneg (Law.nonneg _ _) (sq_nonneg _)

end Virial.RandomMatching.Inverse.Noise
