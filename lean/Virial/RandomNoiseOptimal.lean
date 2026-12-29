import Virial.RandomNoiseSublinear

/-! Exact asymptotic optimum among all decision rules on a single count.
For the lower bound compare every decision region to a cycle event at
floor(k/2). For the upper bound use the public sublinear decoder. -/
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift Bass

variable {r : ℕ} {l : Filter ℕ} {k : ℕ → ℕ}
  {P Q : (n : ℕ) → Law (Pairing n r)} {μ ν : Means}

theorem optimal_of_short {S T : ℝ} {δ η : ℕ → ℝ} (hd : 3 ≤ r) (hl : l ≤ atTop)
    (hk : Tendsto (fun n => (k n:ℝ)/n) l (𝓝 0))
    (hp : ShortInput P μ k l S δ) (hq : ShortInput Q ν k l T η)
    (A : ℕ → Set ℝ) (ha : Tendsto (fun n => countError (P n) (Q n) (k n) (A n)) l
      (𝓝 (limitRisk μ ν))) :
    Tendsto (fun n => optimalError (P n) (Q n) (k n)) l (𝓝 (limitRisk μ ν)) := by
  have he := ((hp.clean.add hq.clean).add hp.small).add hq.small
  simp only [zero_add] at he
  have hconst : Tendsto (fun _ : ℕ => limitRisk μ ν) l (𝓝 (limitRisk μ ν)) := tendsto_const_nhds
  have hb := hconst.sub he
  rw [sub_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb ha ?_
    (Eventually.of_forall fun _ => optimal_le _ _ _ _)
  filter_upwards [sublinear_range hd hl hk,hp.near,hq.near] with n hn h₁ h₂
  exact (sub_le_sub (limit_le_prefix μ ν (k n / 2)) le_rfl).trans
    (risk_lower hd hn.1 le_rfl h₁ h₂)

/-- The optimal sum of the two count-testing errors converges to the infimum
of the finite Poisson overlaps. No spectral separation is assumed. -/
theorem optimal_error {a : ℝ} {F G : Base r} (hd : 3 ≤ r) (hl : l ≤ atTop)
    (ha : 0 ≤ a) (hu : a ≤ 1)
    (hF : ∀ᶠ n in l, admissible F n) (hG : ∀ᶠ n in l, admissible G n) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ → ℕ, Tendsto k l atTop → logRange l k c →
      Tendsto (fun n => optimalError (experiment F hd ha n) (experiment G hd ha n) (k n)) l
        (𝓝 (limitRisk (F.profile hd ha hu).means (G.profile hd ha hu).means)) := by
  rcases ha.eq_or_lt with he|ha'
  · subst a
    refine ⟨1,zero_lt_one,fun k _ _ => ?_⟩
    rw [same_at_zero F G hd, means_zero F G hd, limit_self]
    simp only [optimal_self]
    exact tendsto_const_nhds
  obtain ⟨c,hc,hp⟩ := ready_of_forward hd hl ha hu hF (forward_pos hd hl ha' hu hF)
  obtain ⟨d,hd',hq⟩ := ready_of_forward hd hl ha hu hG (forward_pos hd hl ha' hu hG)
  refine ⟨min c d,lt_min hc hd',?_⟩
  intro k hg hk
  obtain ⟨hk',_,_,h₁⟩ := hp k hg (restrict_range hl (min_le_left _ _) hk)
  obtain ⟨_,_,_,h₂⟩ := hq k hg (restrict_range hl (min_le_right _ _) hk)
  exact optimal_of_short hd hl hk' h₁ h₂
    (fun n => region n r (k n) (depth n r (k n)) (F.profile hd ha hu).means
      (G.profile hd ha hu).means) (sublinear_error hd hl ha hu hF hG hg hk')

/-- At larger orders the prefix rule still gives an asymptotic upper
bound on the optimum. The data need not reduce to a cycle vector. -/
theorem sublinear_upper {a : ℝ} {F G : Base r} (hd : 3 ≤ r) (hl : l ≤ atTop)
    (ha : 0 ≤ a) (hu : a ≤ 1) (hF : ∀ᶠ n in l, admissible F n)
    (hG : ∀ᶠ n in l, admissible G n) (hg : Tendsto k l atTop)
    (hk : Tendsto (fun n => (k n:ℝ)/n) l (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in l, optimalError (experiment F hd ha n) (experiment G hd ha n) (k n) <
      limitRisk (F.profile hd ha hu).means (G.profile hd ha hu).means + ε := by
  have h := sublinear_error hd hl ha hu hF hG hg hk
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_of_pos_right _ he))] with n hn
  exact lt_of_le_of_lt (optimal_le _ _ _ (region n r (k n) (depth n r (k n))
    (F.profile hd ha hu).means (G.profile hd ha hu).means)) hn

/-- At and above the cutoff the optimum itself converges to zero at
every growing sublinear order. -/
theorem sublinear_optimal_zero {a : ℝ} {F G : Base r} (hd : 3 ≤ r) (hl : l ≤ atTop)
    (ha : 0 ≤ a) (hu : a ≤ 1) (hF : ∀ᶠ n in l, admissible F n)
    (hG : ∀ᶠ n in l, admissible G n) (hg : Tendsto k l atTop)
    (hk : Tendsto (fun n => (k n:ℝ)/n) l (𝓝 0))
    (hv : ∃ z ∈ Profile.changed (F.profile hd ha hu) (G.profile hd ha hu),
      Real.sqrt ((r:ℝ)-1) ≤ a * Real.sqrt ‖z‖) :
    Tendsto (fun n => optimalError (experiment F hd ha n) (experiment G hd ha n) (k n))
      l (𝓝 0) := by
  obtain ⟨A,hA⟩ := sublinear_recovery hd hl ha hu hF hG hg hk hv
  refine squeeze_zero (fun n => ?_) (fun n => optimal_le _ _ _ (A n)) hA
  exact le_ciInf fun _ => add_nonneg (event_nonneg _ _) (event_nonneg _ _)

end Virial.RandomMatching.Inverse.Noise
