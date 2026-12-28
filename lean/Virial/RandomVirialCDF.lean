import Virial.RandomVirialDistribution

/-!
# The limiting virial distribution is a probability measure

Finite-prefix distribution functions are right-continuous by dominated
convergence for countable sums. Their infimum is still right-continuous.
Tightness of the full graph maximum excludes any escape of mass at infinity.
-/

noncomputable section
open Filter Topology MeasureTheory
open scoped Classical
namespace Virial.RandomMatching.Inventory

variable {r m : ℕ}

private theorem event_mono (hr : 3 ≤ r) {P Q : Vector m → Prop}
    (h : ∀ z, P z → Q z) : poissonEvent r P ≤ poissonEvent r Q := by
  have hs (E : Vector m → Prop) :
      Summable (fun z => if E z then poisson r m z else 0) := by
    refine Summable.of_nonneg_of_le ?_ ?_ (poisson_total hr m).summable
    · intro z
      split
      · exact poisson_nonneg hr z
      · exact le_rfl
    · intro z
      split
      · exact le_rfl
      · exact poisson_nonneg hr z
  refine (hs P).tsum_le_tsum ?_ (hs Q)
  intro z
  by_cases hp : P z
  · rw [if_pos hp, if_pos (h z hp)]
  · rw [if_neg hp]
    split
    · exact poisson_nonneg hr z
    · exact le_rfl

private theorem event_tendsto {α : Type*} {L : Filter α} (hr : 3 ≤ r)
    (P : α → Vector m → Prop) (Q : Vector m → Prop)
    (h : ∀ z, ∀ᶠ y in L, P y z ↔ Q z) :
    Tendsto (fun y => poissonEvent r (P y)) L (𝓝 (poissonEvent r Q)) := by
  let F := fun y z => if P y z then poisson r m z else 0
  let G := fun z => if Q z then poisson r m z else 0
  refine tendsto_tsum_of_dominated_convergence (f := F) (g := G)
    (poisson_total hr m).summable ?_ ?_
  · intro z
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h z] with y hy
    by_cases hz : Q z
    · simp only [F,G,if_pos hz,if_pos (hy.mpr hz)]
    · simp only [F,G,if_neg hz,if_neg (mt hy.mp hz)]
  · refine Eventually.of_forall fun y z => ?_
    have hp := poisson_nonneg hr z
    by_cases hz : P y z
    · simp only [F, if_pos hz, Real.norm_eq_abs, abs_of_nonneg hp, le_refl]
    · simpa only [F, if_neg hz, norm_zero] using hp

theorem finiteVirialCDF_mono (hr : 3 ≤ r) (m : ℕ) : Monotone (finiteVirialCDF r m) := by
  intro x y hxy
  unfold finiteVirialCDF
  exact event_mono hr (fun _ hz => hz.trans hxy)

theorem finiteVirialCDF_right (hr : 3 ≤ r) (m : ℕ) (x : ℝ) :
    ContinuousWithinAt (finiteVirialCDF r m) (Set.Ici x) x := by
  refine event_tendsto (m := m) (L := nhdsWithin x (Set.Ici x)) hr
    (fun y z => virialPrefix r m (extend z) ≤ y)
    (fun z => virialPrefix r m (extend z) ≤ x) ?_
  intro z
  by_cases h : virialPrefix r m (extend z) ≤ x
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact iff_of_true (h.trans (Set.mem_Ici.mp hy)) h
  · have hx := lt_of_not_ge h
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)] with y hy
    exact iff_of_false (not_le.mpr hy) h

theorem virialCDF_mono (hr : 3 ≤ r) : Monotone (virialCDF r) := by
  intro x y hxy
  exact le_of_tendsto_of_tendsto' (finiteVirialCDF_tendsto hr x)
    (finiteVirialCDF_tendsto hr y) (fun b => finiteVirialCDF_mono hr (b+2) hxy)

theorem virialCDF_unit (hr : 3 ≤ r) (x : ℝ) :
    0 ≤ virialCDF r x ∧ virialCDF r x ≤ 1 := by
  have h (b : ℕ) : 0 ≤ finiteVirialCDF r (b+2) x ∧ finiteVirialCDF r (b+2) x ≤ 1 :=
    poissonEvent_bounds hr _
  have ht := finiteVirialCDF_tendsto hr x
  exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds ht (fun b => (h b).1),
    le_of_tendsto_of_tendsto' ht tendsto_const_nhds (fun b => (h b).2)⟩

theorem virialCDF_le_prefix (hr : 3 ≤ r) (b : ℕ) (x : ℝ) :
    virialCDF r x ≤ finiteVirialCDF r (b+2) x := by
  unfold virialCDF
  refine ciInf_le ⟨0,?_⟩ b
  rintro y ⟨i,rfl⟩
  exact (poissonEvent_bounds hr _).1

theorem virialCDF_right (hr : 3 ≤ r) (x : ℝ) :
    ContinuousWithinAt (virialCDF r) (Set.Ici x) x := by
  change Tendsto (virialCDF r) (nhdsWithin x (Set.Ici x)) (𝓝 (virialCDF r x))
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact ha.trans_le (virialCDF_mono hr (Set.mem_Ici.mp hy))
  · intro a ha
    obtain ⟨b,hb⟩ := ((finiteVirialCDF_tendsto hr x).eventually (gt_mem_nhds ha)).exists
    have ht : Tendsto (finiteVirialCDF r (b+2)) (nhdsWithin x (Set.Ici x))
        (𝓝 (finiteVirialCDF r (b+2) x)) := finiteVirialCDF_right hr _ x
    filter_upwards [ht.eventually (gt_mem_nhds hb)] with y hy
    exact (virialCDF_le_prefix hr b y).trans_lt hy

theorem virialCDF_negative (hr : 3 ≤ r) {x : ℝ} (hx : x < 0) :
    virialCDF r x = 0 := by
  have hfalse (z : Vector 2) : ¬ virialPrefix r 2 (extend z) ≤ x := by
    obtain ⟨k,hk,_,he,_⟩ := orderMax_attained (le_refl 2)
      (fun i => virialWeight r i * |cycleTarget r (extend z) i|)
    rw [virialPrefix,he]
    exact not_le.mpr (hx.trans_le (mul_nonneg (virialWeight_pos hr hk).le (abs_nonneg _)))
  have h : finiteVirialCDF r 2 x = 0 := by
    unfold finiteVirialCDF poissonEvent
    simp only [hfalse, if_false, tsum_zero]
  exact le_antisymm ((virialCDF_le_prefix hr 0 x).trans_eq h) (virialCDF_unit hr x).1

theorem virialCDF_atBot (hr : 3 ≤ r) : Tendsto (virialCDF r) atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
  exact (virialCDF_negative hr hx).symm

theorem virialCDF_atTop (hr : 3 ≤ r) : Tendsto (virialCDF r) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    let δ := (1-b)/3
    have hd : 0 < δ := by unfold δ; linarith
    obtain ⟨C,_,hc⟩ := virial_max_tight hr hd
    obtain ⟨n,hn,h⟩ := (hc.and (virialCDF_bounds hr C (by norm_num : (0:ℝ)<1) hd)).exists
    change 1-δ < graphVirialCDF n r C at hn
    have hu : b < virialCDF r (C+1) := by
      have hδ : 3*δ = 1-b := by unfold δ; ring
      linarith only [hn,h.2,hδ,hd]
    filter_upwards [eventually_ge_atTop (C+1)] with x hx
    exact hu.trans_le (virialCDF_mono hr hx)
  · intro b hb
    exact Eventually.of_forall fun x => (virialCDF_unit hr x).2.trans_lt hb

def virialStieltjes (hr : 3 ≤ r) : StieltjesFunction ℝ :=
  ⟨virialCDF r, virialCDF_mono hr, virialCDF_right hr⟩

def virialLaw (hr : 3 ≤ r) : Measure ℝ := (virialStieltjes hr).measure

theorem virialLaw_probability (hr : 3 ≤ r) : IsProbabilityMeasure (virialLaw hr) :=
  (virialStieltjes hr).isProbabilityMeasure (virialCDF_atBot hr) (virialCDF_atTop hr)

theorem virialLaw_cdf (hr : 3 ≤ r) :
    ProbabilityTheory.cdf (virialLaw hr) = virialStieltjes hr :=
  ProbabilityTheory.cdf_measure_stieltjesFunction (virialStieltjes hr)
    (virialCDF_atBot hr) (virialCDF_atTop hr)

/-- The graph distribution converges at every continuity point of
the CDF of the constructed probability measure. -/
theorem virialLaw_limit (hr : 3 ≤ r) {x : ℝ}
    (hx : ContinuousAt (ProbabilityTheory.cdf (virialLaw hr)) x) :
    Tendsto (fun n => graphVirialCDF n r x) atTop
      (𝓝 (ProbabilityTheory.cdf (virialLaw hr) x)) := by
  rw [virialLaw_cdf hr] at hx ⊢
  exact virial_distribution hr hx

end Virial.RandomMatching.Inventory
