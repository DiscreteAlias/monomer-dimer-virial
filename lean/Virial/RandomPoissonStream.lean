import Virial.RandomFixedCounts
import Mathlib.Probability.Independence.InfinitePi

/-!
# A common probability space for the Poisson prefixes

The coordinate indexed by the number of edges has parameter zero
outside the even lengths at least four. Every finite prefix has the
product law used for the uniform graph approximation.
-/

noncomputable section
open MeasureTheory
open scoped Classical
namespace Virial.RandomMatching.Inventory
open Stein.Smoothing

variable {m r : ℕ}

def streamCoordinate (hr : 3 ≤ r) (i : ℕ) : PMF ℕ :=
  ⟨fun j => ENNReal.ofReal (mass (parameter r i) j), by
    have h := mass_total (parameter r i)
    have he := ENNReal.ofReal_tsum_of_nonneg
      (mass_nonneg (parameter_nonneg hr i)) h.summable
    rw [h.tsum_eq, ENNReal.ofReal_one] at he
    rw [he]
    exact ENNReal.summable.hasSum⟩

def stream (hr : 3 ≤ r) : Measure (ℕ → ℕ) :=
  Measure.infinitePi (X := fun _ : ℕ => ℕ) (fun i : ℕ => (streamCoordinate hr i).toMeasure)

theorem stream_probability (hr : 3 ≤ r) : IsProbabilityMeasure (stream hr) := by
  unfold stream
  infer_instance

theorem stream_marginal (hr : 3 ≤ r) (i : ℕ) :
    (stream hr).map (fun z => z i) = (streamCoordinate hr i).toMeasure :=
  Measure.infinitePi_map_eval (X := fun _ : ℕ => ℕ)
    (fun j => (streamCoordinate hr j).toMeasure) i

theorem stream_independent (hr : 3 ≤ r) :
    ProbabilityTheory.iIndepFun (fun i : ℕ => fun z : ℕ → ℕ => z i) (stream hr) :=
  ProbabilityTheory.iIndepFun_infinitePi (Ω := fun _ : ℕ => ℕ) (𝓧 := fun _ => ℕ)
    (P := fun j => (streamCoordinate hr j).toMeasure)
    (X := fun _ => id) (fun _ => measurable_id)

def streamPrefix (m : ℕ) (z : ℕ → ℕ) : Vector m := fun i => z i.val

theorem measurable_streamPrefix (m : ℕ) : Measurable (streamPrefix m) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply i.val

theorem stream_atom (hr : 3 ≤ r) (v : Vector m) :
    stream hr {z | streamPrefix m z = v} = ENNReal.ofReal (poisson r m v) := by
  let s : Finset ℕ := Finset.univ.image (@Fin.val (m+1))
  let t : ℕ → Set ℕ := fun i => {if h : i < m+1 then v ⟨i,h⟩ else 0}
  have he : {z | streamPrefix m z = v} = Set.pi (↑s) t := by
    ext z
    constructor
    · intro h i hi
      change streamPrefix m z = v at h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (show i ∈ s from hi)
      change z j.val = if h : j.val < m+1 then v ⟨j.val,h⟩ else 0
      rw [dif_pos j.isLt]
      exact congrFun h j
    · intro h
      change streamPrefix m z = v
      funext j
      have hj : j.val ∈ s := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
      have hz : z j.val ∈ t j.val := h j.val hj
      change z j.val = if h : j.val < m+1 then v ⟨j.val,h⟩ else 0 at hz
      rw [dif_pos j.isLt] at hz
      exact hz
  rw [he,stream,Measure.infinitePi_pi _ (s := s) (t := t)
    (fun _ _ => measurableSet_singleton _)]
  unfold s poisson productMass
  rw [Finset.prod_image Fin.val_injective.injOn, ENNReal.ofReal_prod_of_nonneg
    (fun i _ => mass_nonneg (parameter_nonneg hr i.val) (v i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [t,dif_pos i.isLt]
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rfl

theorem stream_event (hr : 3 ≤ r) (m : ℕ) (P : Vector m → Prop) :
    (stream hr).real {z | P (streamPrefix m z)} = poissonEvent r P := by
  let E : Vector m → Set (ℕ → ℕ) := fun v => {z | streamPrefix m z = v ∧ P v}
  have hu : {z | P (streamPrefix m z)} = ⋃ v, E v := by
    ext z
    simp [E]
  have hd : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun z hi hj => hij (hi.1.symm.trans hj.1)
  have hm (v : Vector m) : MeasurableSet (E v) := by
    by_cases h : P v
    · simp only [E,h,and_true]
      exact measurable_streamPrefix m (measurableSet_singleton v)
    · simp [E,h]
  have hn (v : Vector m) : (0 : ℝ) ≤ if P v then poisson r m v else 0 := by
    split
    · exact poisson_nonneg hr v
    · exact le_rfl
  have hl (v : Vector m) : (if P v then poisson r m v else 0) ≤ poisson r m v := by
    split
    · exact le_rfl
    · exact poisson_nonneg hr v
  have hs := Summable.of_nonneg_of_le hn hl (poisson_total hr m).summable
  rw [measureReal_def,hu,measure_iUnion hd hm,
    ← ENNReal.toReal_ofReal (poissonEvent_bounds hr P).1,poissonEvent,
    ENNReal.ofReal_tsum_of_nonneg hn hs]
  congr 1
  refine tsum_congr fun v => ?_
  by_cases h : P v
  · simpa only [E,h,and_true,if_true] using stream_atom hr v
  · simp [E,h]

end Virial.RandomMatching.Inventory
