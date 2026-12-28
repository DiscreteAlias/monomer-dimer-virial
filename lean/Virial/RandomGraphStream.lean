import Virial.RandomGraphKernel
import Virial.RandomPoissonStream

/-!
# One Poisson sequence shared by the graph samples of all sizes

At each size, the prefix selects a graph drawn from the corresponding
conditional column of the table. We use independent draws for every
size and every possible vector. The graph selected at one size has
exactly the joint table with the corresponding prefix of the stream.
-/

noncomputable section
open MeasureTheory
open scoped Classical
namespace Virial.RandomMatching.Inventory

variable {r n : ℕ} {c : ℝ}

abbrev GraphIndex (c : ℝ) := Σ n : ℕ, Vector (logCut c n)
abbrev GraphChoices (c : ℝ) := ∀ i : GraphIndex c, Code i.1
abbrev JointSpace (c : ℝ) := (ℕ → ℕ) × GraphChoices c

def choiceLaw (r : ℕ) (T : ∀ n, GraphTable n (logCut c n)) : Measure (GraphChoices c) :=
  Measure.infinitePi (X := fun i : GraphIndex c => Code i.1)
    (fun i => (kernel r (T i.1) i.2).toMeasure)

theorem choice_probability (r : ℕ) (T : ∀ n, GraphTable n (logCut c n)) :
    IsProbabilityMeasure (choiceLaw r T) := by
  unfold choiceLaw
  infer_instance

theorem choice_atom (r : ℕ) (T : ∀ n, GraphTable n (logCut c n))
    (i : GraphIndex c) (a : Code i.1) :
    choiceLaw r T {y | y i = a} = kernel r (T i.1) i.2 a := by
  have he : (choiceLaw r T).map (fun y => y i) = (kernel r (T i.1) i.2).toMeasure :=
    Measure.infinitePi_map_eval (X := fun j : GraphIndex c => Code j.1)
      (fun j => (kernel r (T j.1) j.2).toMeasure) i
  have hm : Measurable (fun y : GraphChoices c => y i) := measurable_pi_apply i
  change choiceLaw r T ((fun y : GraphChoices c => y i) ⁻¹' {a}) = _
  rw [← Measure.map_apply hm (measurableSet_singleton a),
    he, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]

def jointLaw (hr : 3 ≤ r) (T : ∀ n, GraphTable n (logCut c n)) :
    Measure (JointSpace c) := (stream hr).prod (choiceLaw r T)

theorem joint_probability (hr : 3 ≤ r) (T : ∀ n, GraphTable n (logCut c n)) :
    IsProbabilityMeasure (jointLaw hr T) := by
  letI := stream_probability hr
  letI := choice_probability r T
  unfold jointLaw
  infer_instance

theorem joint_marginal (hr : 3 ≤ r) (T : ∀ n, GraphTable n (logCut c n)) :
    (jointLaw hr T).map Prod.fst = stream hr := by
  letI := choice_probability r T
  rw [jointLaw,Measure.map_fst_prod,measure_univ,one_smul]

def sampleGraph (n : ℕ) (w : JointSpace c) : Adj n :=
  decode n (w.2 ⟨n, streamPrefix (logCut c n) w.1⟩)

theorem joint_fiber (v : Vector (logCut c n)) (A : Adj n) :
    {w : JointSpace c | streamPrefix (logCut c n) w.1 = v ∧ sampleGraph n w = A} =
      {z | streamPrefix (logCut c n) z = v} ×ˢ
        {y : GraphChoices c | y ⟨n,v⟩ = (decode n).symm A} := by
  ext w
  simp only [Set.mem_setOf_eq,Set.mem_prod,sampleGraph]
  refine and_congr_right fun h => ?_
  rw [h]
  exact (decode n).apply_eq_iff_eq_symm_apply

theorem joint_atom (hr : 3 ≤ r) (T : ∀ n, GraphTable n (logCut c n))
    (ht : GraphMarginals r (T n)) (v : Vector (logCut c n)) (A : Adj n) :
    jointLaw hr T {w | streamPrefix (logCut c n) w.1 = v ∧ sampleGraph n w = A} =
      ENNReal.ofReal (T n A v) := by
  letI := choice_probability r T
  rw [joint_fiber v A,jointLaw,Measure.prod_prod,stream_atom,choice_atom,
    kernel_atom ht v,Equiv.apply_symm_apply]

def jointPiece (n : ℕ) (P : Adj n → Vector (logCut c n) → Prop)
    (x : Vector (logCut c n) × Adj n) : Set (JointSpace c) :=
  {w | streamPrefix (logCut c n) w.1 = x.1 ∧ sampleGraph n w = x.2 ∧ P x.2 x.1}

theorem jointPiece_measurable (n : ℕ) (P : Adj n → Vector (logCut c n) → Prop)
    (x : Vector (logCut c n) × Adj n) : MeasurableSet (jointPiece n P x) := by
  by_cases h : P x.2 x.1
  · simp only [jointPiece,h,and_true]
    rw [joint_fiber x.1 x.2]
    have h₁ : MeasurableSet {z | streamPrefix (logCut c n) z = x.1} :=
      measurable_streamPrefix _ (measurableSet_singleton x.1)
    have hm : Measurable (fun y : GraphChoices c => y ⟨n,x.1⟩) := measurable_pi_apply _
    have h₂ : MeasurableSet {y : GraphChoices c | y ⟨n,x.1⟩ = (decode n).symm x.2} :=
      hm (measurableSet_singleton ((decode n).symm x.2))
    exact h₁.prod h₂
  · simp [jointPiece,h]

theorem joint_union (n : ℕ) (P : Adj n → Vector (logCut c n) → Prop) :
    {w : JointSpace c | P (sampleGraph n w) (streamPrefix (logCut c n) w.1)} =
      ⋃ x, jointPiece n P x := by
  ext w
  constructor
  · intro h
    exact Set.mem_iUnion.mpr ⟨(streamPrefix (logCut c n) w.1,sampleGraph n w),rfl,rfl,h⟩
  · intro h
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp h
    change P (sampleGraph n w) (streamPrefix (logCut c n) w.1)
    rw [hx.1,hx.2.1]
    exact hx.2.2

theorem joint_event_measurable (n : ℕ) (P : Adj n → Vector (logCut c n) → Prop) :
    MeasurableSet {w : JointSpace c | P (sampleGraph n w) (streamPrefix (logCut c n) w.1)} := by
  rw [joint_union n P]
  exact MeasurableSet.iUnion (jointPiece_measurable n P)

theorem joint_event (hr : 3 ≤ r) (T : ∀ n, GraphTable n (logCut c n)) {n : ℕ}
    (ht : GraphMarginals r (T n)) (P : Adj n → Vector (logCut c n) → Prop) :
    (jointLaw hr T).real {w | P (sampleGraph n w) (streamPrefix (logCut c n) w.1)} =
      graphEvent (T n) P := by
  have hd : Pairwise (fun x y => Disjoint (jointPiece n P x) (jointPiece n P y)) := by
    intro x y hxy
    exact Set.disjoint_left.mpr fun w hx hy => hxy
      (Prod.ext (hx.1.symm.trans hy.1) (hx.2.1.symm.trans hy.2.1))
  have hp (v : Vector (logCut c n)) (A : Adj n) :
      (0 : ℝ) ≤ if P A v then T n A v else 0 := by
    split
    · exact ht.nonneg _ _
    · exact le_rfl
  have hn (v : Vector (logCut c n)) : (0 : ℝ) ≤ ∑ A, if P A v then T n A v else 0 :=
    Finset.sum_nonneg fun A _ => hp v A
  have hl (v : Vector (logCut c n)) :
      (∑ A, if P A v then T n A v else 0) ≤ poisson r (logCut c n) v := by
    rw [← ht.cols v]
    refine Finset.sum_le_sum fun A _ => ?_
    split
    · exact le_rfl
    · exact ht.nonneg _ _
  have hs := Summable.of_nonneg_of_le hn hl (poisson_total hr _).summable
  rw [measureReal_def,joint_union n P,measure_iUnion hd (jointPiece_measurable n P),
    ENNReal.tsum_prod',graphEvent,← ENNReal.toReal_ofReal (tsum_nonneg hn),
    ENNReal.ofReal_tsum_of_nonneg hn hs]
  refine congrArg ENNReal.toReal (tsum_congr fun v => ?_)
  rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun A _ => hp v A)]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases h : P A v
  · simpa only [jointPiece,h,and_true,if_true] using joint_atom hr T ht v A
  · simp [jointPiece,h]

end Virial.RandomMatching.Inventory
