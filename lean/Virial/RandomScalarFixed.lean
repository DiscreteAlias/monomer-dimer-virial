import Virial.RandomCircuitPatterns
import Virial.RandomScalarPatterns
import Virial.RandomVirialLimit

/-!
# Fixed-prefix Poisson comparison for the circuit inventory

The pairing model includes the parallel-pair count. Once each averaged
forcing discrepancy vanishes, the exact mean limits and a finite sum give
the raw event estimate. Conditioning then removes the length-two coordinate.
-/

noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching.Stein.Scalar
open Inventory

variable {m r : ℕ}

theorem active_center (hr : 3 ≤ r) {i : ℕ} (hi : active i) :
    center r i = rawParameter r i := by
  rcases hi with h | h
  · subst i
    rw [rawParameter, if_pos rfl]
    simpa using center_even hr 1
  · have h₂ : i ≠ 2 := by omega
    rw [rawParameter, if_neg h₂, parameter, if_pos h]
    obtain ⟨j,hj⟩ := h.2
    rw [hj, ← two_mul, center_even hr]

theorem fixed_mean_limit (hr : 3 ≤ r) (i : Fin (m+1)) :
    Tendsto (fun n => means (circuitPatterns n r m) i) atTop (𝓝 (rawParameter r i.val)) := by
  by_cases hi : active i.val
  · simp_rw [circuitPatterns_mean]
    rw [← active_center hr hi]
    exact cMean_limit hr i.val
  · have hz (n : ℕ) : means (circuitPatterns n r m) i = 0 := by
      rw [← count_mean]
      simp only [circuitPatterns_counts, inactive_observed i hi, Nat.cast_zero, pairAvg_const]
    simp_rw [hz, inactive_mean r hi]
    exact tendsto_const_nhds

theorem fixed_raw_of_averaged (hr : 3 ≤ r)
    (h : ∀ i : Fin (m+1), Tendsto (fun n => averaged (circuitPatterns n r m) i)
      atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n, RawBound n r m (ε n) := by
  let E (n : ℕ) (i : Fin (m+1)) :=
    (6 / Real.sqrt (rawParameter r i.val)) *
      (|rawParameter r i.val - means (circuitPatterns n r m) i| +
        2 * averaged (circuitPatterns n r m) i)
  have he (i : Fin (m+1)) : Tendsto (fun n => E n i) atTop (𝓝 0) := by
    have hu := (tendsto_const_nhds (x := rawParameter r i.val)).sub (fixed_mean_limit hr i)
    simpa only [E, sub_self, abs_zero, mul_zero, add_zero] using
      (hu.abs.add ((h i).const_mul 2)).const_mul (6 / Real.sqrt (rawParameter r i.val))
  refine ⟨fun n => ∑ i, E n i, ?_, fun n =>
    rawBound_of_averaged hr (circuitPatterns n r m) (circuitPatterns_counts m)⟩
  have ht : Tendsto (fun n => ∑ i, E n i) atTop (𝓝 (∑ _i : Fin (m+1), (0 : ℝ))) := by
    exact tendsto_finset_sum _ fun i _ => he i
  simpa using ht

theorem fixed_counts_of_averaged (hr : 3 ≤ r) (hm : 2 ≤ m)
    (h : ∀ i : Fin (m+1), Tendsto (fun n => averaged (circuitPatterns n r m) i)
      atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, Inventory.CountBound n r m (ε n) := by
  obtain ⟨ε,he,ht⟩ := fixed_raw_of_averaged hr h
  obtain ⟨a,ha,hs⟩ := simplicity_floor (by omega : 0 < r)
  refine ⟨fun n => 2 * ε n / a, ?_, ?_⟩
  · simpa only [mul_zero, zero_div] using (he.const_mul 2).div_const a
  · filter_upwards [eventually_ge_atTop r, hs] with n hn h₂
    have hc := condition_events hr hm hn (ht n)
    have hε : 0 ≤ ε n := (abs_nonneg _).trans (ht n (fun _ => True))
    intro S hS
    exact (hc S hS).trans (div_le_div_of_nonneg_left (by positivity) ha h₂)

end Virial.RandomMatching.Stein.Scalar
