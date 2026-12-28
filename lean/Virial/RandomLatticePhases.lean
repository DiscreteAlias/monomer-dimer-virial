import Virial.RandomUniversalAsymptotic

/-!
# Phase subsequences of the graph normalization

The center has vanishing increments. Taking the last count before it
passes an integer shifted by a prescribed offset realizes that offset
as a limit, including the tie at the left endpoint. The inverse profile
is a sum of two exponentials. A strict midpoint inequality separates
the limiting normalizations at the tie and at the half-step.
-/

noncomputable section
open Filter Topology
namespace Virial.RandomMatching

variable {r h : ℝ}

theorem graphCenter_step_zero (hr : 2 < r) :
    Tendsto (fun n => graphCenter r (n+1) - graphCenter r n) atTop (𝓝 0) := by
  have hr' : 0 < r := by linarith
  have hl := Real.log_pos (by linarith : 1 < r)
  have ht : Tendsto (fun n => r ^ (graphCenter r n - 1)) atTop atTop := by
    simp only [Real.rpow_def_of_pos hr']
    refine Real.tendsto_exp_atTop.comp (tendsto_atTop.2 fun b => ?_)
    filter_upwards [(graphCenter_tendsto_atTop hr).eventually
      (eventually_ge_atTop (b / Real.log r + 1))] with n hn
    change b ≤ Real.log r * (graphCenter r n - 1)
    rw [mul_comm]
    exact (div_le_iff₀ hl).mp (by linarith)
  have hu : Tendsto (fun n => 2 / r ^ (graphCenter r n - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
  · intro n
    exact sub_nonneg.mpr ((graphCenter_strictMono hr) (Nat.lt_succ_self n)).le
  intro n
  have hs := graphCenter_strictMono hr (Nat.lt_succ_self n)
  have he := graphCenter_eq hr (n+1)
  rw [Nat.cast_add,Nat.cast_one] at he
  have h := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ r) (sub_le_sub_right hs.le 1))
    (sub_nonneg.mpr (graphCenter_ge_one hr (n+1)))
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [h,he,graphCenter_eq hr n]

private theorem center_predecessors (hr : 2 < r) (h : ℝ) :
    ∃ p : ℕ → ℕ, Tendsto p atTop atTop ∧
      ∀ᶠ i in atTop, graphCenter r (p i) ≤ (i:ℝ) - h ∧ (i:ℝ) - h < graphCenter r (p i + 1) := by
  have hex (i : ℕ) : ∃ n, (i:ℝ) - h < graphCenter r n :=
    ((graphCenter_tendsto_atTop hr).eventually (eventually_gt_atTop ((i:ℝ) - h))).exists
  let f (i : ℕ) := Nat.find (hex i)
  have hf (i : ℕ) : (i:ℝ) - h < graphCenter r (f i) := Nat.find_spec (hex i)
  have hg : Tendsto f atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (graphCenter r b + h))] with i hi
    by_contra! he
    linarith only [hi,hf i,graphCenter_strictMono hr he]
  refine ⟨fun i => f i - 1, tendsto_atTop.2 fun b => ?_, ?_⟩
  · filter_upwards [hg.eventually (eventually_gt_atTop b)] with i hi
    omega
  filter_upwards [hg.eventually (eventually_gt_atTop 0)] with i hi
  have hm : f i - 1 < Nat.find (hex i) := Nat.sub_lt hi (by decide)
  exact ⟨le_of_not_gt (Nat.find_min (hex i) hm), by
    rw [Nat.sub_add_cancel hi]
    exact hf i⟩

theorem latticeProfile_continuous (hr : 2 < r) : Continuous (latticeProfile r) := by
  have hr' : 0 < r := by linarith
  have ht := latticeTheta_pos hr
  unfold latticeProfile
  simp only [Real.rpow_def_of_pos hr',Real.rpow_def_of_pos ht]
  exact Continuous.div (by fun_prop) (by fun_prop) (fun _ => by positivity)

/-- Every phase in the fundamental interval is approached along a subsequence. -/
theorem latticePeak_subsequence (hr : 2 < r)
    (ha : latticeOffset r ≤ h) (hb : h < latticeOffset r + 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i => latticePeak r (graphCenter r (φ i))) atTop (𝓝 (latticeProfile r h)) := by
  obtain ⟨p,hp,hq⟩ := center_predecessors hr h
  have ht : Tendsto (fun i : ℕ => (i:ℝ) - graphCenter r (p i)) atTop (𝓝 h) := by
    have hu := ((graphCenter_step_zero hr).comp hp).const_add h
    rw [add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [hq] with i hi
      linarith only [hi.1]
    · filter_upwards [hq] with i hi
      simp only [Function.comp_apply]
      linarith only [hi.2]
  have hl : Tendsto (fun i => latticePeak r (graphCenter r (p i))) atTop
      (𝓝 (latticeProfile r h)) := by
    refine ((latticeProfile_continuous hr).tendsto h |>.comp ht).congr' ?_
    filter_upwards [hq, ht.eventually (gt_mem_nhds hb)] with i hi hu
    have he : latticeOrder r (graphCenter r (p i)) = (i:ℤ) := by
      rw [latticeOrder,Int.ceil_eq_iff,Int.cast_natCast]
      exact ⟨by linarith only [hu],by linarith only [ha,hi.1]⟩
    simp only [Function.comp_apply, latticePeak, latticeValue, he, Int.cast_natCast]
  obtain ⟨ψ,hψ,hpψ⟩ := strictMono_subseq_of_tendsto_atTop hp
  exact ⟨p ∘ ψ,hpψ,hl.comp hψ.tendsto_atTop⟩

private theorem profile_inv (hr : 2 < r) (t : ℝ) :
    (latticeProfile r t)⁻¹ = latticeTheta r ^ (-t) + (r * latticeTheta r) ^ (-t) := by
  have ht := latticeTheta_pos hr
  have hr' : 0 < r := by linarith
  rw [latticeProfile, inv_div, Real.mul_rpow hr'.le ht.le, Real.rpow_neg ht.le,
    div_eq_mul_inv, add_mul, one_mul]

private theorem exp_midpoint {b : ℝ} (hb : 0 < b) (t : ℝ) :
    b ^ (-t) + b ^ (-(t+1)) - 2 * b ^ (-(t+1/2)) =
      b ^ (-t) * (b ^ (-(1:ℝ)/2) - 1)^2 := by
  rw [show -(t+1) = -t + (-(1:ℝ)/2 + -(1:ℝ)/2) by ring,
    show -(t+1/2) = -t + -(1:ℝ)/2 by ring,
    Real.rpow_add hb, Real.rpow_add hb, Real.rpow_add hb]
  ring

/-- The half-step phase has strictly larger peak than the tie phase. -/
theorem latticeProfile_half_step (hr : 2 < r) :
    latticeProfile r (latticeOffset r) < latticeProfile r (latticeOffset r + 1/2) := by
  have ht := latticeTheta_pos hr
  have hr' : 0 < r := by linarith
  let a := latticeOffset r
  have hs : 1 < latticeTheta r ^ (-(1:ℝ)/2) := by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_gt ht
      (latticeTheta_lt_one hr) (show -(1:ℝ)/2 < 0 by norm_num)
  have h₁ : 0 < latticeTheta r ^ (-a) * (latticeTheta r ^ (-(1:ℝ)/2) - 1)^2 :=
    mul_pos (Real.rpow_pos_of_pos ht _) (pow_pos (sub_pos.mpr hs) _)
  have h₂ : 0 ≤ (r*latticeTheta r) ^ (-a) * ((r*latticeTheta r) ^ (-(1:ℝ)/2) - 1)^2 :=
    by positivity
  rw [← exp_midpoint ht] at h₁
  rw [← exp_midpoint (mul_pos hr' ht)] at h₂
  have he : (latticeProfile r (a+1))⁻¹ = (latticeProfile r a)⁻¹ :=
    congrArg Inv.inv (latticeProfile_step_tie hr)
  rw [profile_inv hr,profile_inv hr] at he
  apply (inv_lt_inv₀ (latticeProfile_pos hr _) (latticeProfile_pos hr _)).mp
  rw [profile_inv hr,profile_inv hr]
  change latticeTheta r ^ (-(a+1/2)) + (r * latticeTheta r) ^ (-(a+1/2)) <
    latticeTheta r ^ (-a) + (r * latticeTheta r) ^ (-a)
  linarith only [h₁,h₂,he]

def graphPowerScale (r : ℝ) (n : ℕ) : ℝ :=
  graphScale r n * (n:ℝ) ^ graphExponent r / (Real.log n) ^ (graphExponent r + 1/4)

def graphPhaseConstant (r : ℝ) : ℝ :=
  2 * latticeTheta r * (1 / Real.log r) ^ ((1:ℝ)/4) * (1 / Real.log r / 2) ^ graphExponent r

theorem graphPowerScale_subsequence (hr : 2 < r)
    (ha : latticeOffset r ≤ h) (hb : h < latticeOffset r + 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (graphPowerScale r ∘ φ) atTop (𝓝 (graphPhaseConstant r * latticeProfile r h)) := by
  obtain ⟨φ,hφ,hp⟩ := latticePeak_subsequence hr ha hb
  refine ⟨φ,hφ,(((graphScale_asymptotic hr).comp hφ.tendsto_atTop).mul hp).congr' ?_⟩
  refine Eventually.of_forall fun i => ?_
  have hg := latticePeak_pos hr (graphCenter r (φ i))
  simp only [Function.comp_apply,graphPowerScale]
  rw [mul_comm (latticePeak _ _), ← div_div, div_mul_cancel₀ _ hg.ne']

/-- The scale without the lattice factor has distinct subsequential limits. -/
theorem graphPowerScale_oscillates (hr : 2 < r) :
    ∃ a b : ℝ, a < b ∧ ∃ φ ψ : ℕ → ℕ, StrictMono φ ∧ StrictMono ψ ∧
      Tendsto (graphPowerScale r ∘ φ) atTop (𝓝 a) ∧
      Tendsto (graphPowerScale r ∘ ψ) atTop (𝓝 b) := by
  obtain ⟨φ,hφ,h₁⟩ := graphPowerScale_subsequence hr (le_refl (latticeOffset r)) (by linarith)
  obtain ⟨ψ,hψ,h₂⟩ := graphPowerScale_subsequence hr
    (show latticeOffset r ≤ latticeOffset r + 1/2 by linarith) (by linarith)
  have hc : 0 < graphPhaseConstant r := by
    have ht := latticeTheta_pos hr
    have hl := Real.log_pos (by linarith : 1 < r)
    unfold graphPhaseConstant
    positivity
  exact ⟨_,_,mul_lt_mul_of_pos_left (latticeProfile_half_step hr) hc,φ,ψ,hφ,hψ,h₁,h₂⟩

end Virial.RandomMatching
