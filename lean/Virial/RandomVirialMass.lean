import Virial.RandomVirialStability

/-!
# The discrete law of the virial maximum

Uniform approximation on events by finite prefixes gives a probability
mass function on the reals. Its support lies in the countable set of
finite-prefix values. Neither tails of the infinite Poisson series nor
a continuity assumption on the test event are needed in this step.
-/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inventory

variable {r m : ℕ}

theorem poisson_event_summable (hr : 3 ≤ r) (P : Vector m → Prop) :
    Summable (fun v => if P v then poisson r m v else 0) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (poisson_total hr m).summable
  · intro v
    split <;> exacts [poisson_nonneg hr v,le_rfl]
  · intro v
    split <;> exacts [le_rfl,poisson_nonneg hr v]

theorem finite_event_add (hr : 3 ≤ r) (m : ℕ) (P Q : ℝ → Prop)
    (hd : ∀ x, P x → Q x → False) :
    finiteVirialEvent r m (fun x => P x ∨ Q x) =
      finiteVirialEvent r m P + finiteVirialEvent r m Q := by
  let f := fun v : Vector m => virialPrefix r m (extend v)
  have hp := poisson_event_summable hr (fun v => P (f v))
  have hq := poisson_event_summable hr (fun v => Q (f v))
  unfold finiteVirialEvent poissonEvent
  rw [← hp.tsum_add hq]
  apply tsum_congr
  intro v
  change (if P (f v) ∨ Q (f v) then poisson r m v else 0) =
    (if P (f v) then poisson r m v else 0) + (if Q (f v) then poisson r m v else 0)
  by_cases h : P (f v)
  · simp [h,hd _ h]
  · simp [h]

theorem virialEvent_add (hr : 3 ≤ r) (P Q : ℝ → Prop)
    (hd : ∀ x, P x → Q x → False) :
    virialEvent r (fun x => P x ∨ Q x) = virialEvent r P + virialEvent r Q :=
  tendsto_nhds_unique (virialEvent_limit hr _) (((virialEvent_limit hr P).add
    (virialEvent_limit hr Q)).congr' (Eventually.of_forall fun m =>
      (finite_event_add hr m P Q hd).symm))

theorem virialEvent_total (hr : 3 ≤ r) : virialEvent r (fun _ => True) = 1 := by
  refine tendsto_nhds_unique (virialEvent_limit hr _) (tendsto_const_nhds.congr' ?_)
  filter_upwards with m
  simp only [finiteVirialEvent,poissonEvent,if_true,(poisson_total hr m).tsum_eq]

theorem virialEvent_bounds (hr : 3 ≤ r) (P : ℝ → Prop) :
    0 ≤ virialEvent r P ∧ virialEvent r P ≤ 1 := by
  refine ⟨ge_of_tendsto' (virialEvent_limit hr P) ?_,le_of_tendsto' (virialEvent_limit hr P) ?_⟩
  · intro m
    exact (poissonEvent_bounds hr _).1
  · intro m
    exact (poissonEvent_bounds hr _).2

def virialMass (r : ℕ) (x : ℝ) := virialEvent r (fun y => y = x)

theorem virialMass_nonneg (hr : 3 ≤ r) (x : ℝ) : 0 ≤ virialMass r x :=
  (virialEvent_bounds hr _).1

theorem virialMass_support (hr : 3 ≤ r) {x : ℝ} (hx : virialMass r x ≠ 0) :
    x ∈ virialAtoms r := by
  by_contra hh
  apply hx
  refine tendsto_nhds_unique (virialEvent_limit hr _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 2] with m hm
  have h (v : Vector m) : virialPrefix r m (extend v) ≠ x := by
    rintro rfl
    exact hh (virialPrefix_mem r hm v)
  simp only [finiteVirialEvent,poissonEvent,if_neg (h _),tsum_zero]

theorem virialMass_sum (hr : 3 ≤ r) (S : Finset ℝ) (P : ℝ → Prop) :
    (∑ x ∈ S, if P x then virialMass r x else 0) =
      virialEvent r (fun x => x ∈ S ∧ P x) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty,notMem_empty,false_and]
    symm
    refine tendsto_nhds_unique (virialEvent_limit hr _) (tendsto_const_nhds.congr' ?_)
    filter_upwards with m
    simp [finiteVirialEvent,poissonEvent]
  | @insert a S ha ih =>
    rw [sum_insert ha, ih]
    by_cases h : P a
    · rw [if_pos h,virialMass,← virialEvent_add hr (fun x => x = a)
        (fun x => x ∈ S ∧ P x) (fun x hx h' => ha (hx ▸ h'.1))]
      congr 1
      ext x
      by_cases he : x = a <;> simp [he,h]
    · rw [if_neg h,zero_add]
      congr 1
      ext x
      by_cases he : x = a <;> simp [he,h]

/-- A finite set of values carries arbitrarily high limiting probability. -/
theorem virialEvent_finite (hr : 3 ≤ r) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset ℝ, 1-ε < virialEvent r (fun x => x ∈ S) := by
  have hh : 0 < ε/2 := by positivity
  obtain ⟨b,hb⟩ := (virialEvent_uniform hr hh).exists
  let f := fun v : Vector b => virialPrefix r b (extend v)
  have hp : Tendsto (fun T : Finset (Vector b) => ∑ v ∈ T, poisson r b v) atTop (𝓝 1) :=
    poisson_total hr b
  obtain ⟨T,hT⟩ := (hp.eventually (lt_mem_nhds (sub_lt_self _ hh))).exists
  let S := T.image f
  let P := fun x => x ∈ S
  have hx : (∑ v ∈ T, poisson r b v) ≤ finiteVirialEvent r b P := by
    have h := poisson_event_summable hr (fun v => P (f v))
    refine le_trans ?_ (h.sum_le_tsum T ?_)
    · exact le_of_eq (sum_congr rfl fun v hv => (if_pos (show P (f v) from
        mem_image_of_mem f hv)).symm)
    · intro v _
      split <;> exacts [poisson_nonneg hr v,le_rfl]
  refine ⟨S,?_⟩
  change 1-ε < virialEvent r P
  linarith only [hx,hT,(abs_le.mp (hb P)).1]

theorem virialMass_event (hr : 3 ≤ r) (P : ℝ → Prop) :
    HasSum (fun x => if P x then virialMass r x else 0) (virialEvent r P) := by
  change Tendsto (fun S : Finset ℝ => ∑ x ∈ S, if P x then virialMass r x else 0)
    atTop (𝓝 (virialEvent r P))
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨B,hB⟩ := virialEvent_finite hr he
  filter_upwards [eventually_ge_atTop B] with S hS
  let Q := fun x => x ∉ S ∧ P x
  have h₁ : virialEvent r P = virialEvent r (fun x => x ∈ S ∧ P x) + virialEvent r Q := by
    rw [← virialEvent_add hr _ _ (fun _ h h' => h'.1 h.1)]
    congr 1
    ext x
    unfold Q
    tauto
  have h₂ : virialEvent r (fun x => x ∈ B) + virialEvent r Q ≤ 1 := by
    rw [← virialEvent_add hr _ _ (fun _ h h' => h'.1 (hS h))]
    exact (virialEvent_bounds hr _).2
  rw [Real.dist_eq,virialMass_sum hr,abs_lt]
  constructor <;> linarith only [h₁,h₂,hB,(virialEvent_bounds hr Q).1,he]

theorem virialMass_total (hr : 3 ≤ r) : HasSum (virialMass r) 1 := by
  simpa only [if_true,virialEvent_total hr] using virialMass_event hr (fun _ => True)

theorem virialMass_cdf (hr : 3 ≤ r) (x : ℝ) :
    HasSum (fun y => if y ≤ x then virialMass r y else 0) (virialCDF r x) := by
  rw [← virialEvent_cdf hr x]
  exact virialMass_event hr _

end Virial.RandomMatching.Inventory
