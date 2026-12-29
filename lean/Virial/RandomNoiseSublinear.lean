import Virial.RandomNoiseDecode
import Virial.RandomNoiseRisk

/-! A single decision rule achieves the limiting Poisson error for every
growing sublinear matching order. This direction uses no reconstruction
of the full matching count from the inventory. -/
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift Bass

variable {r : ℕ} {F G : Base r} {a : ℝ} {l : Filter ℕ} {k : ℕ → ℕ}

theorem means_ext {μ ν : Means} (h : ∀ i, μ.rate i = ν.rate i) : μ = ν := by
  cases μ
  cases ν
  congr 1
  exact funext h

theorem means_zero (F G : Base r) (hd : 3 ≤ r) :
    (F.profile hd (le_refl (0:ℝ)) zero_le_one).means =
      (G.profile hd (le_refl (0:ℝ)) zero_le_one).means := by
  apply means_ext
  intro i
  unfold Base.profile
  rw [graph_rates,graph_rates]
  simp

theorem limit_vanish {μ ν : Means} (h : Inverse.Separated μ ν) : limitRisk μ ν = 0 := by
  apply tendsto_nhds_unique (prefix_limit μ ν)
  exact squeeze_zero (fun _ => overlap_nonneg _ _) (fun _ => overlap_affinity _ _) h.vanish

/-- With public depth and the likelihood comparison of the two prefix laws,
the sum of errors converges to the infimum of their finite overlaps. -/
theorem sublinear_error (hd : 3 ≤ r) (hl : l ≤ atTop) (ha : 0 ≤ a) (hu : a ≤ 1)
    (hF : ∀ᶠ n in l, admissible F n) (hG : ∀ᶠ n in l, admissible G n)
    (hg : Tendsto k l atTop) (hk : Tendsto (fun n => (k n:ℝ)/n) l (𝓝 0)) :
    Tendsto (fun n => countError (experiment F hd ha n) (experiment G hd ha n) (k n)
      (region n r (k n) (depth n r (k n))
        (F.profile hd ha hu).means (G.profile hd ha hu).means)) l
      (𝓝 (limitRisk (F.profile hd ha hu).means (G.profile hd ha hu).means)) := by
  rcases ha.eq_or_lt with he|ha'
  · subst a
    rw [same_at_zero F G hd, means_zero F G hd, limit_self]
    simp only [countError_self]
    exact tendsto_const_nhds
  obtain ⟨ε,hε,hp⟩ := decoded_sublinear hd hl ha' hu hF hg hk
  obtain ⟨η,hη,hq⟩ := decoded_sublinear hd hl ha' hu hG hg hk
  have h := (prefix_limit (F.profile hd ha hu).means (G.profile hd ha hu).means).comp
    (depth_grows hd hl hg hk)
  have e := hε.add hη
  rw [zero_add] at e
  have h₁ := h.sub e
  have h₂ := h.add e
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [hp,hq] with n hp' hq'
    have hh := decoded_risk hp' hq'
    rw [abs_sub_comm] at hh
    exact sub_le_iff_le_add'.mpr (sub_le_iff_le_add.mp (abs_le.mp hh).2)
  · filter_upwards [hp,hq] with n hp' hq'
    exact sub_le_iff_le_add'.mp (abs_le.mp (decoded_risk hp' hq')).2

/-- Consistent one-count testing for every growing k = o(n) when the
spectral condition holds, including equality. No converse at this scale. -/
theorem sublinear_recovery (hd : 3 ≤ r) (hl : l ≤ atTop) (ha : 0 ≤ a) (hu : a ≤ 1)
    (hF : ∀ᶠ n in l, admissible F n) (hG : ∀ᶠ n in l, admissible G n)
    (hg : Tendsto k l atTop) (hk : Tendsto (fun n => (k n:ℝ)/n) l (𝓝 0))
    (hv : ∃ z ∈ Profile.changed (F.profile hd ha hu) (G.profile hd ha hu),
      Real.sqrt ((r:ℝ)-1) ≤ a * Real.sqrt ‖z‖) :
    tests (experiment F hd ha) (experiment G hd ha) k l := by
  have h := sublinear_error hd hl ha hu hF hG hg hk
  rw [limit_vanish (Profile.separated_of_visible (zero_lt_one.trans (q_pos hd)) ha hv)] at h
  exact ⟨fun n => region n r (k n) (depth n r (k n))
    (F.profile hd ha hu).means (G.profile hd ha hu).means, h⟩

end Virial.RandomMatching.Inverse.Noise
