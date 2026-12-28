import Virial.RandomPairing
import Virial.RandomCoordinates
import Virial.RandomAmplitude

/-! Transfer nonnegative moments from permutations to simple graphs. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching

theorem sum_simple_pairings {n r : ℕ} (f : Adj n → ℝ) :
    (∑ p : Pairing n r, if SimplePair p then f (pairGraph p) else 0) =
      (r.factorial ^ (2*n) : ℝ) * ∑ A ∈ graphs n r, f A := by
  let F (A : Adj n) (p : Pairing n r) := if pairGraph p = A then f A else 0
  have hp (p : Pairing n r) :
      (if SimplePair p then f (pairGraph p) else 0) = ∑ A ∈ graphs n r, F A p := by
    by_cases h : SimplePair p
    · have hg : pairGraph p ∈ graphs n r := mem_graphs.mpr (simplePair_iff_regular.mp h)
      rw [if_pos h, sum_eq_single_of_mem _ hg]
      · simp [F]
      · intro b _ hne
        simp [F, Ne.symm hne]
    · rw [if_neg h]
      refine (sum_eq_zero ?_).symm
      intro A hA
      unfold F
      refine if_neg ?_
      rintro rfl
      exact h (simplePair_iff_regular.mpr (mem_graphs.mp hA))
  simp_rw [hp]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun A hA => ?_
  unfold F
  rw [← sum_filter, sum_const, card_pairFiber (mem_graphs.mp hA), nsmul_eq_mul, Nat.cast_pow]

theorem mean_transfer {n r : ℕ} {c M : ℝ} (hc : 0 < c)
    (hs : c ≤ pairingFraction n r SimplePair)
    (f : Adj n → ℝ) (g : Pairing n r → ℝ)
    (hfg : ∀ p, SimplePair p → f (pairGraph p) = g p)
    (hpos : ∀ p, 0 ≤ g p) (hM : 0 ≤ M)
    (hm : ∑ p, g p ≤ Fintype.card (Pairing n r) * M) :
    ∑ A ∈ graphs n r, f A ≤ (graphs n r).card * (M / c) := by
  have hcard : 0 < (Fintype.card (Pairing n r) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩)
  have hfac : 0 < (r.factorial ^ (2*n) : ℝ) :=
    pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) _
  unfold pairingFraction at hs
  rw [card_simple_pairings, Nat.cast_mul, Nat.cast_pow, le_div_iff₀ hcard] at hs
  apply (mul_le_mul_iff_right₀ hfac).mp
  rw [← sum_simple_pairings]
  calc
    _ ≤ ∑ p, g p := by
      apply sum_le_sum
      intro p _
      split
      · exact (hfg _ ‹_›).le
      · exact hpos _
    _ ≤ _ := hm
    _ = c * (Fintype.card (Pairing n r) : ℝ) * (M / c) := by field_simp
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right hs (div_nonneg hM hc.le)).trans_eq ?_
      ring

theorem coord_congr {n q j : ℕ} {f g : ℕ → ℝ} (h : ∀ i, i ≤ j → f i = g i) :
    coord n q f j = coord n q g j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have he : (∑ i ∈ range j, coord n q f i * level n i q j) =
        ∑ i ∈ range j, coord n q g i * level n i q j := by
      refine sum_congr rfl fun i hi => ?_
      have hl := mem_range.mp hi
      rw [ih i hl (fun k hk => h k (by omega))]
    rw [coord_eq, coord_eq n q g, he, h j le_rfl]

theorem normalized_coord_zero {n r : ℕ} (A : Adj n) :
    coord n (r-1) (normalized r A) 0 = 1 := by
  rw [coord_eq]
  simp [normalized, matchingCount_zero, pairingMean, level, B]

/-- A second moment bound for positive pairing levels suffices. -/
theorem squareBound_of_pairing {r : ℕ}
    (hs : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ pairingFraction n r SimplePair)
    (F : ∀ n, Pairing n r → ℕ → ℝ)
    (hf : ∀ n p, SimplePair p → ∀ i, i ≤ n → F n p i = normalized r (pairGraph p) i)
    {K : ℝ} (hk : 0 < K)
    (hm : ∀ᶠ n : ℕ in atTop, ∀ j, 1 ≤ j → j ≤ n →
      ∑ p : Pairing n r, (coord n (r-1) (F n p) j)^2 ≤
      (Fintype.card (Pairing n r) : ℝ) * (K * ((j:ℝ)+1) *
        (2 * Real.sqrt ((r:ℝ)-1) / (((r:ℝ)-1)+1))^j)^2) :
    SquareBound r := by
  obtain ⟨c,hc,hs⟩ := hs
  refine ⟨1 + K / Real.sqrt c, by positivity, ?_⟩
  filter_upwards [hs, hm] with n hs hn
  intro j hj
  have hk' : 0 < K / Real.sqrt c := by positivity
  by_cases hz : j = 0
  · subst j
    simp only [normalized_coord_zero, one_pow, sum_const, nsmul_eq_mul, mul_one,
      Nat.cast_zero, zero_add, pow_zero]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith : 1 ≤ 1 + K / Real.sqrt c))
  let x := ((j:ℝ)+1) * (2 * Real.sqrt ((r:ℝ)-1) / (((r:ℝ)-1)+1))^j
  have hb := mean_transfer hc hs (fun A => (coord n (r-1) (normalized r A) j)^2)
    (fun p => (coord n (r-1) (F n p) j)^2)
    (fun p hp => congrArg (fun z : ℝ => z^2)
      (coord_congr (fun i hi => (hf n p hp i (hi.trans hj)).symm)))
    (fun _ => sq_nonneg _) (sq_nonneg _) (hn j (by omega) hj)
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [mul_assoc K, mul_assoc (1 + K / Real.sqrt c)]
  change (K * x)^2 / c ≤ ((1 + K / Real.sqrt c) * x)^2
  have he : (K * x)^2 / c = (K / Real.sqrt c)^2 * x^2 := by
    rw [div_pow, Real.sq_sqrt hc.le, mul_pow, div_mul_eq_mul_div]
  rw [he, mul_pow (1 + K / Real.sqrt c) x]
  exact mul_le_mul_of_nonneg_right (by nlinarith : (K / Real.sqrt c)^2 ≤ (1 + K / Real.sqrt c)^2) (sq_nonneg x)

end Virial.RandomMatching
