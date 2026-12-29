import Virial.RandomBicycleResidualLimit

/-! A deterministic finite identity now suffices for the conditioned
concentration statement. No moment estimates are assumed here. -/
noncomputable section
open Filter Topology
namespace Virial.RandomMatching.Bicycle.Explore
open Inverse Inverse.Lift Inverse.Estimation Inverse.Bass Inverse.Noise

variable {F : Base 9} {N : ℕ} {A B ε : ℝ} {e : ℕ}

def Grouped (C : Chart F (sheets N) N) (A B : ℝ) (e : ℕ) :=
  ∃ (ι : Type) (G : Grouping ι rate B) (H : Paths G),
    G.cost A e ∧ idealCritical C (order N) = H.sum (order N) N

theorem Grouped.bound {C : Chart F (sheets N) N} (h : Grouped C A B e)
    (ha : 0 ≤ A) (hb : 1 ≤ B) :
    idealCritical C (order N) ≤ overlapConstant A B e * ((order N+1:ℝ)*rate^(order N)/N)^2 := by
  obtain ⟨ι,G,H,hw,he⟩ := h
  rw [he,H.exact_sum]
  exact (le_abs_self _).trans (overlap_bound (by linarith [rate_bounds.1] : 6 ≤ rate)
    hb ha _ _ G.sizes G.marks G.w G.first G.second hw)

theorem critical_scale (c : ℝ) :
    Tendsto (fun N : ℕ => c * ((order N+1:ℝ)*rate^(order N)/N)^2 / (signal N)^2)
      atTop (𝓝 0) := by
  have hz : Tendsto (fun t : ℕ => 1/(t+1:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hh := ((hz.pow 2).const_mul c).comp order_grows
  simp only [show (0:ℝ)^2 = 0 by norm_num,mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  rw [eq_div_iff (sq_pos_of_pos (signal_pos hn)).ne']
  simp only [Function.comp_apply,signal]
  have h0 : 0 < (order N+1:ℝ) := by positivity
  field_simp
  <;> ring

def FiniteGoal (F : Base 9) (A B : ℝ) (e : ℕ) :=
  ∀ᶠ N in atTop, ∀ C : Chart F (sheets N) N,
    canonical F (by decide) (sheets N) = C.law → Grouped C A B e

theorem grouped_variance (hF : F.order = 48) (ha : 0 ≤ A) (hb : 1 ≤ B)
    (h : FiniteGoal F A B e) :
    Tendsto (fun N => variance (beforeNine F N) (order N) / signal N ^ 2) atTop (𝓝 0) := by
  have ht := residue_limit.add (critical_scale (overlapConstant A B e))
  rw [add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    div_nonneg (variance_nonneg _ _) (sq_nonneg _)) ?_ ht
  filter_upwards [variance_reduced F hF,h] with N hh hg
  obtain ⟨C,hc,hv⟩ := hh
  have he := hv.trans (add_le_add le_rfl ((hg C hc).bound ha hb))
  simpa only [Pi.add_apply,add_div] using div_le_div_of_nonneg_right he (sq_nonneg (signal N))

theorem grouped_concentration (hF : F.order = 48) (ha : 0 ≤ A) (hb : 1 ≤ B)
    (h : FiniteGoal F A B e) (hε : 0 < ε) :
    Tendsto (fun N => eventMass (afterNine F N)
      (largeDeviation (beforeNine F N) (order N) (ε * signal N))) atTop (𝓝 0) := by
  exact conditional_transfer (size := sheets) (beforeNine F)
    (fun N => largeDeviation (beforeNine F N) (order N) (ε * signal N)) (Real.exp_pos _)
    (simplicity_limit hF keep_pos keep_le)
    (raw_concentration (size := sheets) _ hε (grouped_variance hF ha hb h))

end Virial.RandomMatching.Bicycle.Explore
