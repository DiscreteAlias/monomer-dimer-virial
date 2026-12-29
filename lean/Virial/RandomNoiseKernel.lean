import Virial.RandomLiftPrecision
import Virial.RandomLiftLower
import Virial.RandomLiftIndependent
import Virial.RandomSingleTesting

/-! Finite randomization and conditioning for labelled pairings. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

def mix (P : Law X) (K : X → Law Y) : Law Y where
  mass y := ∑ x, P.mass x * (K x).mass y
  nonneg y := sum_nonneg fun x _ => mul_nonneg (P.nonneg _) ((K x).nonneg _)
  total := by
    have h := hasSum_fintype (fun y => ∑ x, P.mass x * (K x).mass y)
    rw [sum_comm] at h
    simpa only [← mul_sum,Lift.total,mul_one] using h

def uniform (s : Finset X) (hs : s.Nonempty) : Law X where
  mass x := if x ∈ s then (s.card : ℝ)⁻¹ else 0
  nonneg x := by split <;> positivity
  total := by
    have hc : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
    have h := hasSum_fintype (fun x => if x ∈ s then (s.card : ℝ)⁻¹ else 0)
    rw [← sum_filter,show univ.filter (· ∈ s) = s by ext; simp,
      sum_const,nsmul_eq_mul,mul_inv_cancel₀ hc.ne'] at h
    exact h

theorem law_ext {P Q : Law X} (h : ∀ x, P.mass x = Q.mass x) : P = Q := by
  cases P
  cases Q
  congr 1
  exact funext h

theorem mix_sum (P : Law X) (K : X → Law Y) (f : Y → ℝ) :
    expectation (mix P K) f = expectation P (fun x => expectation (K x) f) := by
  simp only [expectation,mix,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem mix_event (P : Law X) (K : X → Law Y) (E : Set Y) :
    eventMass (mix P K) E = expectation P (fun x => eventMass (K x) E) := by
  simp only [exp_eq, mix_sum]

theorem one (P : Law X) : eventMass P Set.univ = 1 := by
  simpa only [eventMass, Set.indicator_univ] using P.total.tsum_eq

theorem prob_le {X : Type} (P : Law X) (E : Set X) : eventMass P E ≤ 1 := by
  refine (eventMass_mono P (Set.subset_univ E)).trans_eq ?_
  simpa only [eventMass,Set.indicator_univ] using P.total.tsum_eq

theorem avg_le (P : Law X) {f : X → ℝ} {u : ℝ} (h : ∀ x, P.mass x ≠ 0 → f x ≤ u) :
    expectation P f ≤ u := by
  refine (sum_le_sum (g := fun x => P.mass x * u) ?_).trans_eq ?_
  · intro x _
    by_cases hx : P.mass x = 0
    · simp [hx]
    exact mul_le_mul_of_nonneg_left (h x hx) (P.nonneg _)
  · rw [← sum_mul,Lift.total,one_mul]

def condition (P : Law X) (A : Set X) (h : 0 < eventMass P A) : Law X where
  mass x := A.indicator P.mass x / eventMass P A
  nonneg x := by
    apply div_nonneg _ h.le
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      exact P.nonneg _
    · rw [Set.indicator_of_notMem hx]
  total := by
    simpa only [div_self h.ne'] using (eventMass_hasSum P A).div_const (eventMass P A)

theorem condition_event (P : Law X) (A : Set X) (h : 0 < eventMass P A) (E : Set X) :
    eventMass (condition P A h) E = eventMass P (A ∩ E) / eventMass P A := by
  rw [eventMass,eventMass,tsum_fintype,tsum_fintype,Finset.sum_div]
  refine sum_congr rfl fun x _ => ?_
  simp [condition,Set.indicator,Set.mem_inter_iff]
  <;> split_ifs <;> simp_all

theorem condition_le (P : Law X) (A : Set X) (h : 0 < eventMass P A) (E : Set X) :
    eventMass (condition P A h) E ≤ eventMass P E / eventMass P A := by
  rw [condition_event]
  exact div_le_div_of_nonneg_right (eventMass_mono P Set.inter_subset_right) h.le

theorem atom {X : Type} [Fintype X] (P : Law X) : ∃ x, 0 < P.mass x := by
  by_contra! h
  have ht : ∑ x, P.mass x ≤ 0 := sum_nonpos fun x _ => h x
  rw [Lift.total] at ht
  exact one_pos.not_ge ht

def large {n r : ℕ} [DecidableEq X] (f : Stub n r → X) (A : ℝ) :=
  ∀ x, 2*(n:ℝ) ≤ A * ((univ.filter fun z => f z = f x).card:ℝ)

end Virial.RandomMatching.Inverse.Noise
