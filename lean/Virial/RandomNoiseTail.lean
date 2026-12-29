import Virial.RandomNoiseTest

/-! A short prefix suffices for the geometry. Control the signed remainder
through the actual, possibly much larger, order by the image inequality. -/
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift Bass

variable {r : ℕ} {F : Base r} {a : ℝ} {l : Filter ℕ} {k : ℕ → ℕ}

theorem forward_pos (hd : 3 ≤ r) (hl : l ≤ atTop) (ha : 0 < a) (hu : a ≤ 1)
    (hF : ∀ᶠ n in l, admissible F n) : Forward F hd ha.le hu l := by
  rcases hu.eq_or_lt with he|he
  · subst a
    exact forward_one hd hl hF
  · exact forward_interior hd hl ha he hF

theorem survival_lower {P : (n : ℕ) → Law (Pairing n r)} {μ : Means} {t : ℝ}
    (hz : μ.rate 0 = 0) (ht : 0 ≤ t) (hw : RawWindow P (withPairs μ t ht) l)
    (hd : 3 ≤ r) (hl : l ≤ atTop) (hg : Tendsto k l atTop)
    (hk : Tendsto (fun n => (k n:ℝ)/n) l (𝓝 0)) :
    ∀ᶠ n in l, Real.exp (-t)/2 ≤ eventMass (P n) (simples n r) := by
  obtain ⟨c,hc,δ,he,h⟩ := hw
  have hb : 0 < Real.exp (-t)/2 := by positivity
  filter_upwards [h,he.eventually (gt_mem_nhds hb),depth_window hd hl hg hk hc,
    tendsto_atTop.1 (depth_grows hd hl hg hk) 1] with n hn hδ hx hm
  have hb' := survival (show 0 < depth n r (k n) from hm) hz ht (hn _ hm hx)
  linarith [(abs_le.mp hb').1]

theorem tight_sublinear (hd : 3 ≤ r) (hl : l ≤ atTop) (ha : 0 ≤ a) (hu : a ≤ 1)
    (hF : ∀ᶠ n in l, admissible F n) (hf : Forward F hd ha hu l)
    (hg : Tendsto k l atTop) (hk : Tendsto (fun n => (k n:ℝ)/n) l (𝓝 0)) :
    ∃ S : ℝ, 1 ≤ S ∧ TightMass (experiment F hd ha) k S l := by
  obtain ⟨A,hA,hb⟩ := (lift_cover (F := F) (law := canonical F hd) hl hd
    (hF.mono fun _ h => canonical_lift hd h)).blocks
  let b := Real.exp (-pairRate r a)/2
  have hpos : 0 < b := by unfold b; positivity
  have hone : b ≤ 1 := by
    unfold b
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (rate_nonneg r ha hu))]
  have hs := survival_lower (P := fun n => before (canonical F hd n) ha)
    (μ := (F.profile hd ha hu).means) rfl (rate_nonneg r ha hu) hf hd hl hg hk
  let T := A/b
  have ht : 0 ≤ T := div_nonneg hA hpos.le
  let S := 1 + 2 * growth r T
  have hS : 1 ≤ S := by
    have h : 0 ≤ growth r T := by unfold growth; positivity
    unfold S; linarith
  refine ⟨S,hS,sparse_tight ht ((sublinear_range hd hl hk).mono fun _ z => z.1)
    ?_ hS (by unfold S; linarith)⟩
  have hx := (hk.const_mul A).eventually (gt_mem_nhds (show A*0 < 1 by simp))
  filter_upwards [hs,hb,hx,(eventually_ge_atTop 1).filter_mono hl] with n he hn hsmall hp
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  change A * ((k n:ℝ)/n) < 1 at hsmall
  rw [← mul_div_assoc,div_lt_iff₀ hn',one_mul] at hsmall
  have hy := raw_symmetry hn.symmetry _ (removed_le n r ha)
  exact ImageBound.sparse hp ht (image_transfer hA hpos hone he (hy.image_bound hp hA hsmall.le))

/-- The decoder reads the original k-count even though its target inventory
only uses lengths up to twice the public depth. -/
theorem depth_inputs (hd : 3 ≤ r) (hl : l ≤ atTop) (ha : 0 < a) (hu : a ≤ 1)
    (hF : ∀ᶠ n in l, admissible F n)
    (hg : Tendsto k l atTop) (hk : Tendsto (fun n => (k n:ℝ)/n) l (𝓝 0)) :
    ∃ (S : ℝ) (δ : ℕ → ℝ), 1 ≤ S ∧ Tendsto δ l (𝓝 0) ∧
      Tendsto (fun n => eventMass (experiment F hd ha.le n)
        {p | ¬ Good p (k n) (depth n r (k n)) S (observation p (k n))}) l (𝓝 0) ∧
      ∀ᶠ n in l, NearLaw (experiment F hd ha.le n) (fun p => inventory p (depth n r (k n)))
        (productLaw (F.profile hd ha.le hu).means (depth n r (k n))) (δ n) := by
  have hf := forward_pos hd hl ha hu hF
  obtain ⟨S,hS,ht⟩ := tight_sublinear hd hl ha.le hu hF hf hg hk
  obtain ⟨c,hc,h⟩ := ready_of_forward hd hl ha.le hu hF hf
  let j := fun n => 2 * depth n r (k n)
  have hj : Tendsto j l atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [tendsto_atTop.1 (depth_grows hd hl hg hk) b] with n hn
    unfold j
    omega
  have hj' : logRange l j c := by
    filter_upwards [depth_window hd hl hg hk hc] with n hn
    simpa only [j,Nat.cast_mul,Nat.cast_ofNat] using hn
  obtain ⟨_,_,δ,H⟩ := h j hj hj'
  refine ⟨S,δ,hS,H.small,good_exact _ k (fun n => depth n r (k n)) hd hS ?_ ht H.clean
    (depth_price hd hl hg hk hS),?_⟩
  · filter_upwards [sublinear_range hd hl hk] with n hn
    exact ⟨hn.1,depth_le _ _ _,hn.2.1⟩
  · filter_upwards [H.near] with n hn
    rw [show j n / 2 = depth n r (k n) by unfold j; omega] at hn
    exact hn

end Virial.RandomMatching.Inverse.Noise
