import Virial.RandomCubicRaw
import Virial.RandomCircuitMean
import Virial.RandomCubicMaxima

/-!
# A growing count law and a joint approximation without a TV hypothesis

The univariate Stein estimate gives agreement up to any edge cutoff
with c log((r−1)^(3/2)) < 1. At degree three such a cutoff can reach
beyond the moving maximum. The terminal result has no external count
estimate among its assumptions.
-/
noncomputable section
open Filter Topology
namespace Virial.RandomMatching.Inventory

variable {r : ℕ} {c : ℝ}

theorem growing_raw_counts (hr : 3 ≤ r) (hc : 0 < c)
    (hu : c < 1 / Real.log (Real.sqrt (((r:ℝ)-1)^3))) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, RawBound n r (logCut c n) (ε n) := by
  apply Stein.growing_raw_of_means hr hc hu
  filter_upwards [smallCut_eventually r hc] with n h
  exact fun i => Stein.means_error hr h.size (by have := h.half; omega) h.collision i

theorem growing_count_bound (hr : 3 ≤ r) (hc : 0 < c)
    (hu : c < 1 / Real.log (Real.sqrt (((r:ℝ)-1)^3))) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, CountBound n r (logCut c n) (ε n) := by
  obtain ⟨ε,he,h⟩ := growing_raw_counts hr hc hu
  exact countBound_of_raw hr hc he h

theorem growing_poisson (hr : 3 ≤ r) (hc : 0 < c)
    (hu : c < 1 / Real.log (Real.sqrt (((r:ℝ)-1)^3))) :
    ∃ (ε : ℕ → ℝ) (J : ∀ n, Table n r (logCut c n)), Tendsto ε atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, Marginals (J n) ∧ 1 - ε n ≤ agreement (J n)) ∧
      ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
        1 - δ < goodMass (J n) (K * prefixRate n (logCut c n)) := by
  have hq : 1 < (r:ℝ)-1 := by
    have hh : (3:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hq' := zero_lt_one.trans hq
  have hs : (r:ℝ)-1 ≤ Real.sqrt (((r:ℝ)-1)^3) := by
    apply (Real.le_sqrt hq'.le (by positivity)).mpr
    exact pow_le_pow_right₀ hq.le (by decide : 2 ≤ 3)
  have hu' := hu.trans_le
    (one_div_le_one_div_of_le (Real.log_pos hq) (Real.log_le_log hq' hs))
  obtain ⟨ε,he,h⟩ := growing_count_bound hr hc hu
  obtain ⟨J,hj,hg⟩ := logarithmic_poisson_of_counts hr hc hu' he h
  exact ⟨ε,J,he,hj,hg⟩

/-- The graph and virial maxima are approximated simultaneously by functions
of one independent Poisson inventory. The graph error is divided by its full
lattice-corrected scale. Both maxima include the perfect-matching boundary. -/
theorem cubic_joint_poisson :
    ∃ (ε : ℕ → ℝ) (J : ∀ n, Table n 3 (cubicCut n)), Tendsto ε atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, Marginals (J n) ∧ 1 - ε n ≤ agreement (J n)) ∧
      (∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
        1 - δ < goodMass (J n) (K * prefixRate n (cubicCut n))) ∧
      ∀ δ a : ℝ, 0 < δ → 0 < a → ∀ᶠ n in atTop,
        1-δ < onMatch (J n) (fun p v => cubicApprox a p (extend v)) := by
  have hu : cubicSlope < 1 / Real.log (Real.sqrt (((↑(3:ℕ):ℝ)-1)^3)) := by
    rw [Nat.cast_ofNat,show (3:ℝ)-1 = 2 by norm_num]
    exact cubicSlope_sqrt
  obtain ⟨ε,J,he,hj,hg⟩ := growing_poisson (le_refl 3) cubicSlope_pos hu
  refine ⟨ε,J,he,hj,hg,?_⟩
  intro δ a hd ha
  filter_upwards [eventually_ge_atTop 3,hj,cubic_joint_inventory (by positivity : 0 < δ/2) ha,
    he.eventually (gt_mem_nhds (by positivity : 0 < δ/2))] with n hn h₁ h₂ h₃
  have h₄ := onMatch_lower hn h₁.1
    (fun p => cubicApprox a p (circuitCount p)) (fun p v => cubicApprox a p (extend v))
    (by intro p; simp only [cubicApprox,graphPrefix_extend,virialPrefix_extend])
  linarith only [h₁.2,h₂,h₃,h₄]

end Virial.RandomMatching.Inventory
