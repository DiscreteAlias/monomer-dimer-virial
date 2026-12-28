import Virial.RandomCommonCoupling
import Virial.RandomStreamLimit

/-!
# The full maxima on a common probability space

The comparison for the graph maximum keeps a moving Poisson functional.
For the virial statistic the target is the actual, almost surely attained
maximum over the infinite family. These comparisons hold simultaneously.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inventory

variable {r m : ℕ} {c : ℝ}

theorem streamPrefix_sup (hr : 3 ≤ r) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, 1-δ < (stream hr).real
      {z | virialPrefix r m (extend (streamPrefix m z)) = streamSup r z} := by
  letI := stream_probability hr
  obtain ⟨b,hb⟩ := eventually_atTop.mp (streamMax_stable hr (by positivity : 0 < δ/2))
  filter_upwards [eventually_ge_atTop (b+2)] with m hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ m)
  rw [Nat.add_comm 2 k]
  let E := fun i => {z | streamMax r i z ≤ streamMax r k z}
  have he (i : ℕ) : MeasurableSet (E i) :=
    measurableSet_le (streamMax_measurable _ _) (streamMax_measurable _ _)
  have hu : Antitone E := by
    intro i j hij z hz
    exact (streamMax_mono r z hij).trans hz
  have h := ge_of_tendsto' (stream_inter hr E he hu) (fun i => (hb k (by omega) i).le)
  refine lt_of_lt_of_le (by linarith : 1 - δ < 1 - δ/2) (h.trans (measureReal_mono ?_))
  intro z hz
  change virialPrefix r (k+2) (extend (streamPrefix (k+2) z)) = streamSup r z
  rw [← streamMax_eq r z (le_refl k)]
  rw [Set.mem_iInter] at hz
  exact (streamMax_eq_sup r z (b := k) hz).symm

theorem graphPrefix_stream (n r m : ℕ) (z : ℕ → ℕ) :
    graphPrefix n r m (extend (streamPrefix m z)) = graphPrefix n r m (fun i => z i) := by
  unfold graphPrefix orderMax
  apply congrArg sSup
  ext x
  simp only [Set.mem_setOf_eq]
  refine exists_congr fun i => and_congr_right fun _ => and_congr_right fun hi => ?_
  unfold graphFromCounts
  rw [target_stream_eq r z hi]

def coupledMaxima (r n : ℕ) (a : ℝ) (w : JointSpace c) : Prop :=
  let A := sampleGraph n w
  |maxError n (graphSeq n r (matchingCount A)) (dRef n r) -
    graphPrefix n r (logCut c n) (fun i => w.1 i)| / graphScale r n < a ∧
  |(n:ℝ) * maxError n (virialSeq (matchingCount A)) (uRef n r) - streamSup r w.1| < a

theorem coupledMaxima_measurable (c : ℝ) (r n : ℕ) (a : ℝ) :
    MeasurableSet {w : JointSpace c | coupledMaxima r n a w} := by
  let f := fun A : Adj n => (n:ℝ) * maxError n (virialSeq (matchingCount A)) (uRef n r)
  have hf : Measurable (fun w : JointSpace c => f (sampleGraph n w)) := by
    intro s _
    exact joint_event_measurable (c := c) n (fun A _ => f A ∈ s)
  have hg := joint_event_measurable (c := c) n (fun A v =>
    |maxError n (graphSeq n r (matchingCount A)) (dRef n r) -
      graphPrefix n r (logCut c n) (extend v)| / graphScale r n < a)
  simp only [graphPrefix_stream] at hg
  have hh : Measurable (fun w : JointSpace c => streamSup r w.1) :=
    (streamSup_measurable r).comp measurable_fst
  exact hg.inter (measurableSet_lt (hf.sub hh).abs (measurable_const : Measurable (fun _ : JointSpace c => a)))

theorem common_joint_approximation (hr : 3 ≤ r) (hc : 1 < c * Real.log r)
    (hu : c < 1 / Real.log ((r:ℝ)-1)) :
    ∃ μ : Measure (JointSpace c), CommonLaw hr μ ∧
      (∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
        1-δ < μ.real {w | coefficientControl r K (sampleGraph n w)
          (streamPrefix (logCut c n) w.1)}) ∧
      ∀ δ a : ℝ, 0 < δ → 0 < a → ∀ᶠ n : ℕ in atTop,
        1-δ < μ.real {w | coupledMaxima r n a w} := by
  obtain ⟨T,ht,hg,h⟩ := graph_joint_poisson hr hc hu
  have hc' := slope_pos_of_center (by exact_mod_cast (show 2 < r by omega) : (2:ℝ) < r) hc
  let μ := jointLaw hr T
  have H : CommonLaw hr μ := joint_common hr T ht
  letI := H.probability
  refine ⟨μ,H,?_,?_⟩
  · intro δ hd
    obtain ⟨K,hK,h₁⟩ := hg δ hd
    refine ⟨K,hK,?_⟩
    filter_upwards [ht,h₁] with n hn h₂
    exact h₂.trans_eq (joint_event hr T hn (coefficientControl r K)).symm
  intro δ a hd ha
  have hd' : 0 < δ/2 := by positivity
  filter_upwards [ht,h (δ/2) a hd' ha,(logCut_grows hc').eventually (streamPrefix_sup hr hd')]
    with n hn h₁ h₂
  let m := logCut c n
  let F := {z | virialPrefix r m (extend (streamPrefix m z)) = streamSup r z}
  have hm : MeasurableSet F := measurableSet_eq_fun
    ((measurable_of_countable (fun v : Vector m => virialPrefix r m (extend v))).comp
      (measurable_streamPrefix m)) (streamSup_measurable r)
  let B := {w : JointSpace c | w.1 ∈ F}
  have hb : MeasurableSet B := measurable_fst hm
  have hB : μ.real B = (stream hr).real F := by
    rw [← H.poisson,map_measureReal_apply measurable_fst hm]
    rfl
  let E := {w : JointSpace c | bothMaxima r a (sampleGraph n w) (streamPrefix m w.1)}
  have hE : 1-δ/2 < μ.real E := h₁.trans_eq (joint_event hr T hn (bothMaxima r a)).symm
  let G := {w : JointSpace c | coupledMaxima r n a w}
  have he : E ⊆ G ∪ Bᶜ := by
    intro w hw
    by_cases hz : w ∈ B
    · left
      change virialPrefix r m (extend (streamPrefix m w.1)) = streamSup r w.1 at hz
      change bothMaxima r a (sampleGraph n w) (streamPrefix m w.1) at hw
      unfold bothMaxima at hw
      rw [hz,graphPrefix_stream] at hw
      exact hw
    · exact Or.inr hz
  have h₃ := (measureReal_mono (μ := μ) he).trans (measureReal_union_le _ _)
  rw [probReal_compl_eq_one_sub hb, hB] at h₃
  change 1-δ/2 < (stream hr).real F at h₂
  change 1-δ < μ.real G
  linarith only [hE,h₂,h₃]

end Virial.RandomMatching.Inventory
