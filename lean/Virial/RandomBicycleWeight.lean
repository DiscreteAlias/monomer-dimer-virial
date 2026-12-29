import Virial.RandomBicycleCycles
import Virial.RandomBicycleFilter

/-!
# The signed bicycle statistic on a raw pairing

Each support carries reciprocal factors for its internal cycles. The
polynomial bound is used for absolute errors and diagonal terms only.
-/
noncomputable section
open Finset
open PowerSeries (X)
open scoped Classical
namespace Virial.RandomMatching.Bicycle

variable {n d : ℕ} {p : Pairing n d} {s : EdgeSet n d}

def family (p : Pairing n d) (t : ℕ) : Finset (EdgeSet n d) :=
  univ.filter fun s => Support p s ∧ Odd s.card ∧ s.card ≤ t

theorem mem_family {t : ℕ} :
    s ∈ family p t ↔ Support p s ∧ Odd s.card ∧ s.card ≤ t := by simp [family]

def cycleFactor (j : ℕ) : Series := (1 + X^j)⁻¹

def weight (t : ℕ) (p : Pairing n d) (s : EdgeSet n d) :=
  term t (diff^3 * (X^s.card * ∏ c ∈ inside p s, cycleFactor c.card))

def statistic (t : ℕ) (p : Pairing n d) :=
  ∑ s ∈ family p t, weight t p s

theorem factor_bound {j : ℕ} (hj : 0 < j) (k : ℕ) :
    |term k (cycleFactor j)| ≤ 1 := by
  have he : cycleFactor j + X^j * cycleFactor j = (1 : Series) := by
    calc
      _ = cycleFactor j * (1 + X^j) := by ring
      _ = _ := PowerSeries.inv_mul_cancel _ (by simp [hj.ne'])
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have h := congrArg (term k) he
    simp only [term,map_add,PowerSeries.coeff_X_pow_mul',PowerSeries.coeff_one] at h
    change |PowerSeries.coeff k (cycleFactor j)| ≤ _
    by_cases hk : j ≤ k
    · have h0 : k ≠ 0 := by omega
      simp only [if_pos hk, if_neg h0, if_neg (Ne.symm h0)] at h
      rw [eq_neg_of_add_eq_zero_left h,abs_neg]
      exact ih _ (by omega)
    · rw [if_neg hk,add_zero] at h
      rw [h]
      split <;> norm_num

def Through (t : ℕ) (A : ℝ) (f : Series) := ∀ i ≤ t, |term i f| ≤ A

theorem through_mul {t : ℕ} {A B : ℝ} {f g : Series}
    (hf : Through t A f) (hg : Through t B g) :
    Through t ((t+1:ℝ) * (A*B)) (f*g) := by
  intro i hi
  rw [term,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have ha := (abs_nonneg _).trans (hf i hi)
  have hb := (abs_nonneg _).trans (hg i hi)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range (i+1), A*B := by
      refine sum_le_sum fun j hj => ?_
      rw [abs_mul]
      exact mul_le_mul (hf _ ((mem_range_succ_iff.mp hj).trans hi)) (hg _ (by omega))
        (abs_nonneg _) ha
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      have hc : (i:ℝ) ≤ t := by exact_mod_cast hi
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem through_diff {t : ℕ} {A : ℝ} {f : Series}
    (hf : Through t A f) : Through t (65*A) (diff*f) := by
  intro i hi
  rw [diff_term]
  have h := hf i hi
  have h' := hf (i-2) (by omega)
  rw [abs_le] at h h' ⊢
  split <;> constructor <;> linarith

theorem inside_bound (p : Pairing n d) (s : EdgeSet n d) (t : ℕ) :
    Through t ((t+1:ℝ)^(inside p s).card) (∏ c ∈ inside p s, cycleFactor c.card) := by
  suffices ∀ U : Finset (EdgeSet n d), U ⊆ inside p s →
      Through t ((t+1:ℝ)^U.card) (∏ c ∈ U, cycleFactor c.card) from this _ Subset.rfl
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro _ i _
    simp only [card_empty,pow_zero,prod_empty,term,PowerSeries.coeff_one]
    split <;> norm_num
  | @insert c U hc ih =>
    intro h
    have hne := (mem_inside.mp (h (mem_insert_self c U))).2.2.1
    have hb : Through t 1 (cycleFactor c.card) := fun k _ => factor_bound (card_pos.mpr hne) k
    rw [prod_insert hc,card_insert_of_notMem hc,pow_succ']
    simpa only [one_mul] using through_mul hb (ih ((subset_insert _ _).trans h))

def polyWeight (t : ℕ) : ℝ := 65^3 * (t+1:ℝ)^3

theorem weight_bound {t : ℕ} (h : s ∈ family p t) :
    |weight t p s| ≤ polyWeight t := by
  obtain ⟨hs,ho,_⟩ := mem_family.mp h
  have hle := three_cycles hs ho
  have hp : Through t ((t+1:ℝ)^3)
      (X^s.card * ∏ c ∈ inside p s, cycleFactor c.card) := by
    intro i hi
    rw [term, PowerSeries.coeff_X_pow_mul']
    split
    · exact (inside_bound p s t (i-s.card) (by omega)).trans
        (pow_le_pow_right₀ (by simp) hle)
    · rw [abs_zero]
      positivity
  have hh := through_diff (through_diff (through_diff hp)) t le_rfl
  rw [weight, show diff^3 = diff * (diff * diff) by ring, mul_assoc, mul_assoc, polyWeight]
  convert hh using 1
  ring

end Virial.RandomMatching.Bicycle
