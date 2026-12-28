import Virial.RandomPoissonStream
import Virial.RandomVirialStability

/-!
# Stabilization along a single infinite sequence of Poisson counts

For every b we compare the maximum based on the first b+2 lengths
with every later maximum. This is an event about the same sample.
Continuity of probability from above allows the last cutoff to go to
infinity. With probability one the supremum is an attained maximum.
-/

noncomputable section
open Filter Topology MeasureTheory
open scoped Classical
namespace Virial.RandomMatching.Inventory

variable {r b m : ℕ}

def streamMax (r b : ℕ) (z : ℕ → ℕ) : ℝ :=
  virialPrefix r (b+2) (fun j => z j)

def streamSup (r : ℕ) (z : ℕ → ℕ) : ℝ := ⨆ b, streamMax r b z

theorem virialPrefix_congr {z z' : ℕ → ℝ} (r m : ℕ)
    (h : ∀ j, j ≤ m → z j = z' j) : virialPrefix r m z = virialPrefix r m z' := by
  unfold virialPrefix orderMax
  apply congrArg sSup
  ext x
  simp only [Set.mem_setOf_eq]
  refine exists_congr fun i => and_congr_right fun _ => and_congr_right fun hi => ?_
  rw [cycleTarget_congr (c := z) (d := z') (j := i) r (fun j hj => h j (hj.trans hi))]

theorem streamMax_eq (r : ℕ) (z : ℕ → ℕ) (h : b ≤ m) :
    streamMax r b z = virialPrefix r (b+2) (extend (streamPrefix (m+2) z)) := by
  apply virialPrefix_congr
  intro j hj
  rw [extend,dif_pos (by omega : j ≤ m+2)]
  rfl

theorem streamMax_measurable (r b : ℕ) : Measurable (streamMax r b) := by
  have hm := measurable_streamPrefix (b+2)
  have hf := measurable_of_countable
    (fun v : Vector (b+2) => virialPrefix r (b+2) (extend v))
  rw [show streamMax r b =
    (fun v : Vector (b+2) => virialPrefix r (b+2) (extend v)) ∘ streamPrefix (b+2) from
      funext fun z => streamMax_eq r z le_rfl]
  exact hf.comp hm

theorem streamSup_measurable (r : ℕ) : Measurable (streamSup r) :=
  Measurable.iSup (streamMax_measurable r)

theorem streamMax_mono (r : ℕ) (z : ℕ → ℕ) : Monotone (fun b => streamMax r b z) := by
  intro i j hij
  let f := fun k => virialWeight r k * |cycleTarget r (fun l => z l) k|
  obtain ⟨k,hk,hki,h₁,_⟩ := orderMax_attained (by omega : 2 ≤ i+2) f
  obtain ⟨_,_,_,h₂,h₃⟩ := orderMax_attained (by omega : 2 ≤ j+2) f
  change orderMax (i+2) f ≤ orderMax (j+2) f
  rw [h₁,h₂]
  exact h₃ k hk (by omega)

theorem streamMax_stable (hr : 3 ≤ r) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ b : ℕ in atTop, ∀ m : ℕ, 1-δ <
      (stream hr).real {z | streamMax r m z ≤ streamMax r b z} := by
  letI := stream_probability hr
  have hd' : 0 < δ/2 := by positivity
  have ht : Tendsto (fun b : ℕ => b+2) atTop atTop :=
    tendsto_atTop.2 (fun i => (eventually_ge_atTop i).mono (fun _ h => by omega))
  filter_upwards [ht.eventually (virial_stable hr hd')] with b hb
  intro m
  rcases le_total m b with hm | hm
  · have he : {z | streamMax r m z ≤ streamMax r b z} = Set.univ :=
      Set.eq_univ_of_forall fun z => streamMax_mono r z hm
    rw [he,probReal_univ]
    exact sub_lt_self _ hd
  let P := fun v : Vector (m+2) =>
    virialPrefix r (m+2) (extend v) ≤ virialPrefix r (b+2) (extend v)
  have he : {z | streamMax r m z ≤ streamMax r b z} =
      {z | P (streamPrefix (m+2) z)} := by
    ext z
    simp only [Set.mem_setOf_eq,P]
    rw [streamMax_eq r z (le_refl m),streamMax_eq r z hm]
  rw [he,stream_event]
  obtain ⟨n,h₁,h₂⟩ := ((hb (m+2) (by omega)).and
    (fixed_event_bound hr (by omega : 2 ≤ m+2) hd')).exists
  let E := fun p : Pairing n r =>
    virialPrefix r (b+2) (circuitCount p) = virialPrefix r (m+2) (circuitCount p)
  have h₃ : simpleProb n r E ≤ simpleProb n r (fun p => P (observed (m+2) p)) := by
    refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card ?_)) (by positivity))
      (by unfold pairingFraction; positivity)
    intro p hp
    obtain ⟨a,d,e⟩ := mem_eventSet.mp hp
    refine mem_eventSet.mpr ⟨a,d,?_⟩
    change virialPrefix r (m+2) (extend (observed (m+2) p)) ≤
      virialPrefix r (b+2) (extend (observed (m+2) p))
    rw [virialPrefix_extend,virialPrefix_congr (z' := circuitCount p) r (b+2)
      (fun i hi => extend_observed p i (by omega))]
    exact e.ge
  change 1-δ/2 < simpleProb n r E at h₁
  linarith only [h₁,h₃,(abs_lt.mp (h₂ P)).2]

theorem stream_inter (hr : 3 ≤ r) (E : ℕ → Set (ℕ → ℕ))
    (he : ∀ i, MeasurableSet (E i)) (hm : Antitone E) :
    Tendsto (fun i => (stream hr).real (E i)) atTop (𝓝 ((stream hr).real (⋂ i, E i))) := by
  letI := stream_probability hr
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop (μ := stream hr)
      (fun i => (he i).nullMeasurableSet) hm ⟨0, measure_ne_top _ _⟩)

theorem streamMax_attained (hr : 3 ≤ r) :
    ∀ᵐ z ∂stream hr, ∃ b : ℕ, ∀ m, streamMax r m z ≤ streamMax r b z := by
  letI := stream_probability hr
  let E := fun b m => {z | streamMax r m z ≤ streamMax r b z}
  let B := ⋃ b, ⋂ m, E b m
  have he (b m : ℕ) : MeasurableSet (E b m) :=
    measurableSet_le (streamMax_measurable _ _) (streamMax_measurable _ _)
  have hm (b : ℕ) : Antitone (E b) := by
    intro i j hij z hz
    exact (streamMax_mono r z hij).trans hz
  have hb : (stream hr).real B = 1 := by
    refine le_antisymm ((measureReal_mono (Set.subset_univ B)).trans_eq probReal_univ) ?_
    apply le_of_forall_pos_le_add
    intro δ hd
    obtain ⟨b,h⟩ := (streamMax_stable hr hd).exists
    have hl := ge_of_tendsto' (stream_inter hr (E b) (he b) (hm b)) (fun i => (h i).le)
    have hu := measureReal_mono (μ := stream hr) (Set.subset_iUnion (fun b => ⋂ m, E b m) b)
    exact sub_le_iff_le_add.mp (hl.trans hu)
  have hB : MeasurableSet B :=
    MeasurableSet.iUnion (fun b => MeasurableSet.iInter (he b))
  have h : B ∈ ae (stream hr) := by
    rw [mem_ae_iff_prob_eq_one hB, ← ofReal_measureReal (measure_ne_top _ _), hb,
      ENNReal.ofReal_one]
  filter_upwards [h] with z hz
  simpa only [B,E,Set.mem_iUnion,Set.mem_iInter,Set.mem_setOf_eq] using hz

theorem streamMax_eq_sup (r : ℕ) (z : ℕ → ℕ) {b : ℕ}
    (h : ∀ m, streamMax r m z ≤ streamMax r b z) :
    streamSup r z = streamMax r b z := by
  unfold streamSup
  have hu : BddAbove (Set.range (fun m => streamMax r m z)) := by
    refine ⟨streamMax r b z, ?_⟩
    rintro _ ⟨i,rfl⟩
    exact h i
  exact le_antisymm (ciSup_le h) (le_ciSup hu b)

theorem streamSup_is_maximum (hr : 3 ≤ r) :
    ∀ᵐ z ∂stream hr, ∃ k : ℕ, 2 ≤ k ∧
      streamSup r z = virialWeight r k * |cycleTarget r (fun i => z i) k| ∧
      ∀ j, 2 ≤ j → virialWeight r j * |cycleTarget r (fun i => z i) j| ≤ streamSup r z := by
  filter_upwards [streamMax_attained hr] with z hz
  obtain ⟨b,hb⟩ := hz
  rw [streamMax_eq_sup r z hb]
  let f := fun j => virialWeight r j * |cycleTarget r (fun i => z i) j|
  obtain ⟨i,hi,_,he,_⟩ := orderMax_attained (by omega : 2 ≤ b+2) f
  refine ⟨i,hi,he,?_⟩
  intro j hj
  obtain ⟨_,_,_,h₁,h₂⟩ := orderMax_attained (by omega : 2 ≤ j+2) f
  refine le_trans ?_ (hb j)
  change f j ≤ orderMax (j+2) f
  rw [h₁]
  exact h₂ j hj (by omega)

end Virial.RandomMatching.Inventory
