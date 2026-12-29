import Virial.RandomBicycleBill

/-! Variance reduced to a single explicit deterministic signed sum. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Bicycle.Explore
open Inverse.Lift Inverse.Estimation Inverse.Bass

variable {N t : ℕ} {F : Base 9}

theorem residue_bound (C : Chart F (sheets N) N) (hn : 0 < N)
    (hw : ∀ k ≤ 2*t, (4096:ℝ) ≤ reward k N) :
    (unsignedCost N C.source C.target t + extra t / N * bothTotal N C.source C.target t critical)
      * polyWeight t^2 ≤ residue t * sparse t N := by
  obtain ⟨ha,hb,hc⟩ := unsigned_tables C.uniform hn hw
  have he : (8:ℝ)^(2*t) = ((8:ℝ)^t)^2 := by rw [Nat.mul_comm,pow_mul]
  rw [he] at hb hc
  have hi (K : Kind (sheets N)) : 0 ≤ bothTotal N C.source C.target t K :=
    sum_nonneg fun _ _ => slotMass_nonneg _ _ _ _ _
  have hp (r k : ℕ) : 0 ≤ budget r k := by unfold budget denom; positivity
  have h := price_compare (total_nonneg N C.source C.target t) (hi high) (hi critical)
    (tariff_pos t).le (show 0 ≤ extra t by unfold extra; positivity)
    (by positivity : (0:ℝ) ≤ 8^t) (hp _ _) (hp _ _) (hp _ _) (Nat.cast_nonneg N)
    (by exact_mod_cast hn) ha hc hb (t:ℝ)
  rw [unsignedCost,residue,sparse_eq,he,mul_right_comm _ (polyWeight t^2)]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

theorem variance_reduced (F : Base 9) (hF : F.order = 48) :
    ∀ᶠ N in atTop, ∃ C : Chart F (sheets N) N,
      canonical F (by decide) (sheets N) = C.law ∧
      variance (beforeNine F N) (order N) ≤
        residue (order N) * sparse (order N) N + idealCritical C (order N) := by
  filter_upwards [nine_table_variance F hF,window_reward,window_small,eventually_gt_atTop 0]
    with N h hw hn hN
  obtain ⟨C,he,hv⟩ := h
  refine ⟨C,he,hv.trans ?_⟩
  have h1 : 2 * order N < N := by have := hn.1; omega
  have h2 : loss (2 * order N) N ≤ 1/2 := by
    rw [loss,div_le_iff₀ (by positivity)]
    linarith only [hn.2,show (0:ℝ) ≤ N by positivity]
  have h3 := (abs_le.mp (critical_correction C h1 h2)).2
  have h4 := residue_bound C hN hw
  simp only [loss,extra,div_eq_mul_inv] at h3 h4
  linarith only [h3,h4]

end Virial.RandomMatching.Bicycle.Explore
