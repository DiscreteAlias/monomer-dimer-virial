import Virial.RandomLevels
import Virial.RandomMoments
import Virial.RandomExponent

/-!
From moments of individual levels to simultaneous positivity.
The second moments need only hold in aggregate, without any
independence between levels or orders.
-/

noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Virial.RandomMatching

private theorem finite_weight_bound {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (m : ℕ)
    (a : ℕ → ℝ) (V : ℕ → ℕ → ℝ) :
    wt n R (fun i => ∑ j ∈ range m, a j * V j i) ≤
      ∑ j ∈ range m, |a j| * wt n R (V j) := by
  induction m with
  | zero => simp [wt_const_eq]
  | succ m ih =>
    simp only [sum_range_succ]
    refine (wt_add_le n hR _ _).trans (add_le_add ih ?_)
    exact (wt_const_mul n R (a m) (V m)).le

/-- Finite second-moment criterion. The amplitudes are normalized by
their shape at i=n. The constant can absorb conditioning on simplicity. -/
def LevelMoments (r : ℕ) : Prop :=
  let q := (r:ℝ)-1
  let ρ := 2 * Real.sqrt q / (q+1)
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ x : Adj n → ℕ → ℝ,
    (∀ A, Regular r A → ∀ i, i ≤ n →
      normalized r A i = ∑ j ∈ range (n+1), x A j * level n j q i) ∧
    (∀ j, j ≤ n → ∑ A ∈ graphs n r, (x A j)^2 ≤
      (graphs n r).card * (C * ((j:ℝ)+1) * ρ^j)^2)

private theorem level_majorant {C a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a*b < 1) :
    Summable (fun j : ℕ => C * ((j:ℝ)+1) * a^j * b^j) := by
  have h' : ‖a*b‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha hb)]
  have hsum := ((summable_pow_mul_geometric_of_norm_lt_one 1 h').add
    (summable_geometric_of_norm_lt_one h')).mul_left C
  refine hsum.congr (fun j => ?_)
  simp only [Pi.add_apply, pow_one, mul_pow]
  ring

theorem counts_of_levels {r : ℕ} (hr : 3 ≤ r) (hm : LevelMoments r) :
    CountsBound r (51/50) := by
  let q := (r:ℝ) - 1
  have hq : 2 ≤ q := by
    have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
    unfold q
    linarith
  have hq0 : 0 < q := by linarith
  let ρ := 2 * Real.sqrt q / (q+1)
  let b := (51/50) * (q-1) / (q-51/50)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hb : 0 < b := by
    unfold b
    exact div_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  obtain ⟨C,hC,hm⟩ := hm
  let d := fun j : ℕ => C * ((j:ℝ)+1) * ρ^j
  let c := fun j : ℕ => d j * b^j
  have hd (j : ℕ) : 0 < d j := by unfold d; positivity
  have hc (j : ℕ) : 0 ≤ c j := mul_nonneg (hd j).le (pow_nonneg hb.le _)
  have hsum : Summable c := level_majorant hρ.le hb.le (weighted_rate_lt_one hq)
  let D := ∑' j, c j
  have hD : 0 ≤ D := tsum_nonneg hc
  intro δ hδ
  let M := D/δ + 1
  have hM : 0 < M := by unfold M; positivity
  have hmδ : D < δ*M := by unfold M; rw [mul_add, mul_div_cancel₀ _ hδ.ne']; linarith
  refine ⟨M,hM.le,?_⟩
  filter_upwards [hm, eventually_ge_atTop r] with n hn hrn
  obtain ⟨x, hx, h₂⟩ := hn
  have hn0 : 0 < n := by omega
  let V := fun j => level n j q
  let S := (51:ℝ)/50
  have hS : 0 ≤ S := by norm_num [S]
  refine fraction_of_mean hrn _ hM hmδ (fun A => wt_nonneg n hS _) ?_
  calc
    _ ≤ ∑ A ∈ graphs n r, ∑ j ∈ range (n+1), |x A j| * wt n S (V j) := by
      refine sum_le_sum fun A hA => ?_
      have he : wt n S (normalized r A) =
          wt n S (fun i => ∑ j ∈ range (n+1), x A j * V j i) := by
        unfold wt
        refine sum_congr rfl fun j hj => ?_
        have hj' := mem_range_succ_iff.mp hj
        have he' : diff j (normalized r A) 0 =
            diff j (fun i => ∑ t ∈ range (n+1), x A t * V t i) 0 :=
          diff_congr fun i _ hi => hx A (mem_graphs.mp hA) i (by omega)
        rw [coeff, coeff, he']
      rw [he]
      exact finite_weight_bound hS _ _ _
    _ ≤ ∑ j ∈ range (n+1), (graphs n r).card * c j := by
      rw [sum_comm]
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_range_succ_iff.mp hj
      rw [← sum_mul]
      have ha : ∑ A ∈ graphs n r, |x A j| ≤ (graphs n r).card * d j :=
        abs_sum_of_squares (graphs n r) (fun A => x A j) (hd j) (h₂ j hj')
      have hv : wt n S (V j) ≤ b^j :=
        wt_level hn0 hj' hq (by norm_num [S]) (by unfold S; linarith)
      unfold c
      rw [← mul_assoc]
      exact mul_le_mul ha hv (wt_nonneg n hS _) (mul_nonneg (by positivity) (hd j).le)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun j _ => hc j)) (by positivity)

/-- The only two hypotheses beyond the fixed degree here are moment estimates.
The second of them only asks about one fixed index at a time. -/
theorem simultaneous_of_moments {r : ℕ} (hr : 3 ≤ r)
    (hl : LevelMoments r) (hb : LogMoments r (51/50)) :
    Tendsto (fun n => fraction n r (fun A => BothPositive n r (matchingCount A)))
      atTop (𝓝 1) :=
  simultaneous_of_blocks hr (by norm_num : (1:ℝ) < 51/50) (counts_of_levels hr hl)
    (fixedBlocks_of_moments (by norm_num) hb)

end Virial.RandomMatching

namespace Virial.RandomMatching

/-- The moment assumptions also control the largest relative error, with no
exclusion of the perfect matching boundary or of orders depending on n. -/
theorem relative_of_moments {r : ℕ} (hr : 3 ≤ r)
    (hl : LevelMoments r) (hb : LogMoments r (51/50)) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => fraction n r (fun A => BothClose n r ε (matchingCount A)))
      atTop (𝓝 1) :=
  relative_of_tight hr (by norm_num : (1:ℝ) < 101/100)
    (tight_of_blocks (by omega) (by norm_num) (by norm_num : (101:ℝ)/100 < 51/50)
      (counts_of_levels hr hl) (fixedBlocks_of_moments (by norm_num) hb)) he

end Virial.RandomMatching
