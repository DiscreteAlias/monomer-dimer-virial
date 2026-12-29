import Virial.RandomLiftRare
import Virial.RandomLiftApprox

/-! A uniform error bound for the clean event and for fixed-row incidences. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift
open Estimation

variable {n r k j : ℕ} {P : Law (Pairing n r)} {A : ℝ}

def simple (P : Law (Pairing n r)) := ∀ p, P.mass p ≠ 0 → SimplePair p

theorem clean_bound (hn : 0 < n) (hA : 0 ≤ A) (hb : ImageBound P A k)
    (hk : k ≤ n) (hs : simple P) :
    eventMass P {p | ¬ CleanSimple p (k/2)} ≤ k * (base r A ^ k / n) := by
  let E := fun j (p : Pairing n r) => ((exceptionalPairs p (j+1)).card:ℝ)
  have he : eventMass P {p | ¬ CleanSimple p (k/2)} ≤
      ∑ j ∈ range k, expectation P (E j) := by
    simp only [eventMass,tsum_fintype,expectation]
    rw [sum_comm (s := range k)]
    refine sum_le_sum fun p _ => ?_
    rw [← mul_sum]
    by_cases hp : P.mass p = 0
    · simp [Set.indicator,hp]
    have hu (j) (_ : j ∈ range k) : 0 ≤ E j p := Nat.cast_nonneg _
    by_cases h : p ∈ {p | ¬ CleanSimple p (k/2)}
    · rw [Set.indicator_of_mem h]
      have hx : ¬Clean p (2*(k/2)) := fun hh => h ⟨hs p hp,hh⟩
      unfold Clean at hx
      push Not at hx
      obtain ⟨d,hd,hne⟩ := hx
      cases d with
      | zero =>
        obtain ⟨s,hs'⟩ := hne
        obtain ⟨hu',hv⟩ := mem_sdiff.mp hs'
        have hz := card_eq_zero.mp (mem_eligiblePairs.mp hu').1
        exact (hv (by simp [hz,mem_doublePairs,DoubleRows])).elim
      | succ j =>
        refine le_mul_of_one_le_right (P.nonneg p) ?_
        have hh : 1 ≤ E j p := by unfold E; exact_mod_cast (show 1 ≤ _ from card_pos.mpr hne)
        exact hh.trans (single_le_sum (f := fun j => E j p) hu (mem_range.mpr (by omega)))
    · rw [Set.indicator_of_notMem h]
      exact mul_nonneg (P.nonneg p) (sum_nonneg hu)
  refine he.trans ?_
  have he' (j) (hj : j ∈ range k) : expectation P (E j) ≤ base r A ^ k / n := by
    have hh : j+1 ≤ k := mem_range.mp hj
    refine (rare_expect ⟨0,hn⟩ hA hb hh hk _ (exceptional_rare _)).trans ?_
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (one_base r hA) hh) (by positivity)
  simpa only [sum_const,nsmul_eq_mul,card_range] using sum_le_sum he'

def touches (x : Fin n) (j : ℕ) (p : Pairing n r) :=
  (circuits p j).filter (fun s => x ∈ rows (s,s.image p))

theorem touches_bound (x : Fin n) (hA : 0 ≤ A) (hb : ImageBound P A k)
    (hj : 0 < j) (hj' : j ≤ k) (hk : k ≤ n) :
    expectation P (fun p => ((touches x j p).card:ℝ)) ≤ base r A ^ k / n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  refine le_trans (rare_expect x hA hb hj' hk (touches x (j+1)) ?_)
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ (one_base r hA) hj') (by positivity))
  intro p s hs
  obtain ⟨hm,hx⟩ := mem_filter.mp hs
  obtain ⟨hc,hl,hr⟩ := mem_eligiblePairs.mp (circuits_sub _ _ hm)
  have ht := (card_image_of_injective s p.injective).trans hc
  refine mem_filter.mpr ⟨mem_univ _,hc,ht,?_⟩
  rw [card_erase_of_mem hx]
  have hb' : (rows (s,s.image p)).card ≤ j+1 :=
    (card_union_le _ _).trans (by
      change (occupiedRows s).card + (occupiedRows (s.image p)).card ≤ j+1
      have h₁ := row_bound hl
      have h₂ := row_bound hr
      omega)
  omega

end Virial.RandomMatching.Inverse.Lift
