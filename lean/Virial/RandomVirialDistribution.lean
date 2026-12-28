import Virial.RandomFixedCounts
import Virial.RandomVirialPoisson

/-!
# The limiting distribution of the full scaled virial maximum

The threshold in the graph size may depend on a fixed prefix. First
take the graph-size limit, then increase the prefix. The count law on
each fixed prefix is proved by the circuit forcing argument.
-/

noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Virial.RandomMatching
variable {n r m : ℕ}

/-- Every sufficiently long fixed prefix gives the required approximation
for all sufficiently large graphs. -/
theorem virial_fixed_approximation (hr : 3 ≤ r) {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, 1-δ < simpleProb n r (fun p =>
      |fullVirial p - virialPrefix r m (circuitCount p)| < ε) := by
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hp := Real.log_pos (by linarith : 1 < (r:ℝ)-1)
  obtain ⟨c,hc,hu⟩ := exists_between (by positivity : (0:ℝ) < 1 / Real.log ((r:ℝ)-1))
  let S : ℝ := 101/100
  have hS : 1 < S := by norm_num [S]
  have hS' := zero_lt_one.trans hS
  obtain ⟨K,_,hK⟩ := logarithmic_inventory hr hc hu (by positivity : 0 < δ/2)
  obtain ⟨M,hM,hg⟩ := residual_tight hr hS.le (by norm_num [S]) (δ/2) (by positivity)
  let u := ε/2/(M+1)
  have hu' : 0 < u := by unfold u; positivity
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 3 hS
  obtain ⟨b,hb⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hu'))
  have hs := (logCut_pow_div hc 7).const_mul K
  rw [mul_zero] at hs
  filter_upwards [eventually_ge_atTop (max 2 b)] with m hm
  filter_upwards [eventually_ge_atTop r,hK,hg,(logCut_grows hc).eventually
    (eventually_ge_atTop m),hs.eventually (gt_mem_nhds (by positivity : 0 < ε/2)),
    smallCut_eventually r hc,virialWeight_uniform hr hS hu'] with n hn h₁ h₂ hml hx hs' hw
  let l := logCut c n
  have hmn : m ≤ n := by have h := hs'.half; omega
  have hm' : 2 ≤ m ∧ b ≤ m := max_le_iff.mp hm
  let P := fun p : Pairing n r => inventoryDistance l p ≤ K * prefixRate n l
  let Q := fun A : Adj n => wt n S (residual n r (matchingCount A)) ≤ M
  let T := fun p : Pairing n r => |fullVirial p - virialPrefix r m (circuitCount p)| < ε
  have hh := simpleProb_inter_le hn P (fun p => Q (pairGraph p)) T (by
    intro p hp hP hQ
    have ht (j : ℕ) (hj : m < j) : (j:ℝ)^3 ≤ u * S^j :=
      (div_le_iff₀ (by positivity)).mp (hb j (hm'.2.trans hj.le)).le
    refine (virialPrefix_bound hr hp hm'.1 hmn hS hu' hw ht).trans_lt ?_
    have ha : u * wt n S (sampleLog p) < ε/2 := by
      have hv : wt n S (sampleLog p) ≤ M := hQ
      refine (mul_lt_mul_of_pos_left (hv.trans_lt (lt_add_one M)) hu').trans_eq ?_
      exact div_mul_cancel₀ _ (by positivity)
    have hz : (m:ℝ)^3 * inventoryDistance m p < ε/2 := by
      have hi : inventoryDistance m p ≤ inventoryDistance l p := truncMass_mono hml _
      have hz₀ : 0 ≤ inventoryDistance m p :=
        truncMass_nonneg _ (fun j => coeff n (sampleLog p) j - cycleTarget r (circuitCount p) j)
      refine lt_of_le_of_lt (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg m)
        (Nat.cast_le.mpr hml) 3) (hi.trans hP) hz₀ (by positivity)) ?_
      change (l:ℝ)^3 * (K * prefixRate n l) < ε/2
      rw [show (l:ℝ)^3 * (K * prefixRate n l) = K * ((l:ℝ)^7/n) by unfold prefixRate; ring]
      exact hx
    linarith only [ha,hz])
  have h₂' : 1-δ/2 < simpleProb n r (fun p => Q (pairGraph p)) := by
    rw [simpleProb,pairing_conditional hn Q]
    exact h₂
  change 1-δ/2 < simpleProb n r P at h₁
  change 1-δ < simpleProb n r T
  linarith only [h₁,h₂',hh]

namespace Inventory

def finiteVirialCDF (r m : ℕ) (x : ℝ) :=
  poissonEvent r (fun z : Vector m => virialPrefix r m (extend z) ≤ x)

def virialCDF (r : ℕ) (x : ℝ) := ⨅ b : ℕ, finiteVirialCDF r (b+2) x

def graphVirialCDF (n r : ℕ) (x : ℝ) :=
  fraction n r (fun A => (n:ℝ) * maxError n (virialSeq (matchingCount A)) (uRef n r) ≤ x)

theorem graphVirialCDF_eq (hn : r ≤ n) (x : ℝ) :
    graphVirialCDF n r x = simpleProb n r (fun p => fullVirial p ≤ x) := by
  rw [graphVirialCDF, ← pairing_conditional hn]
  rfl

theorem prefix_event_limit (hr : 3 ≤ r) (hm : 2 ≤ m) (x : ℝ) :
    Tendsto (fun n => simpleProb n r (fun p => virialPrefix r m (circuitCount p) ≤ x))
      atTop (𝓝 (finiteVirialCDF r m x)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [fixed_event_bound hr hm he] with n hn
  rw [Real.dist_eq]
  have h := hn (fun z => virialPrefix r m (extend z) ≤ x)
  simp only [virialPrefix_extend] at h
  exact h

private theorem simpleProb_mono_aux {P Q : Pairing n r → Prop}
    (h : ∀ p, P p → Q p) : simpleProb n r P ≤ simpleProb n r Q := by
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card ?_)) (by positivity))
    (by unfold pairingFraction; positivity)
  intro p hp
  obtain ⟨a,b,c⟩ := mem_eventSet.mp hp
  exact mem_eventSet.mpr ⟨a,b,h p c⟩

theorem finiteVirialCDF_antitone (hr : 3 ≤ r) (x : ℝ) :
    Antitone (fun b : ℕ => finiteVirialCDF r (b+2) x) := by
  intro a b hab
  refine le_of_tendsto_of_tendsto' (prefix_event_limit hr (by omega : 2 ≤ b+2) x)
    (prefix_event_limit hr (by omega : 2 ≤ a+2) x) (fun n => ?_)
  apply simpleProb_mono_aux
  intro p hp
  let f := fun i => virialWeight r i * |cycleTarget r (circuitCount p) i|
  obtain ⟨j,hj,hja,he,_⟩ := orderMax_attained (by omega : 2 ≤ a+2) f
  obtain ⟨k,_,_,he',hg⟩ := orderMax_attained (by omega : 2 ≤ b+2) f
  change orderMax (a+2) f ≤ x
  change orderMax (b+2) f ≤ x at hp
  rw [he]
  rw [he'] at hp
  exact (hg j hj (by omega)).trans hp

theorem finiteVirialCDF_tendsto (hr : 3 ≤ r) (x : ℝ) :
    Tendsto (fun b : ℕ => finiteVirialCDF r (b+2) x) atTop (𝓝 (virialCDF r x)) := by
  apply tendsto_atTop_ciInf (finiteVirialCDF_antitone hr x)
  refine ⟨0,?_⟩
  rintro y ⟨b,rfl⟩
  exact (poissonEvent_bounds hr _).1

/-- A two-sided approximation of the true distribution by its limiting CDF,
with an arbitrary displacement of the threshold. -/
theorem virialCDF_bounds (hr : 3 ≤ r) (x : ℝ) {a δ : ℝ} (ha : 0 < a) (hd : 0 < δ) :
    ∀ᶠ n in atTop, virialCDF r (x-a) - δ < graphVirialCDF n r x ∧
      graphVirialCDF n r x < virialCDF r (x+a) + δ := by
  have h₀ : 0 < δ/3 := by positivity
  have ht : Tendsto (fun b : ℕ => b+2) atTop atTop :=
    tendsto_atTop.2 (fun i => (eventually_ge_atTop i).mono (fun _ h => by omega))
  have hl := (finiteVirialCDF_tendsto hr (x-a)).eventually
    (lt_mem_nhds (sub_lt_self _ h₀))
  have hu := (finiteVirialCDF_tendsto hr (x+a)).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ h₀))
  obtain ⟨b,h₁,h₂,h₃⟩ := ((ht.eventually
    (virial_fixed_approximation hr ha h₀)).and (hl.and hu)).exists
  have hb : 2 ≤ b+2 := by omega
  have hl' := (prefix_event_limit hr hb (x-a)).eventually
    (lt_mem_nhds (sub_lt_self _ h₀))
  have hu' := (prefix_event_limit hr hb (x+a)).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ h₀))
  filter_upwards [eventually_ge_atTop r,h₁,hl',hu'] with n hn h h₄ h₅
  rw [graphVirialCDF_eq hn]
  let P := fun p : Pairing n r =>
    |fullVirial p - virialPrefix r (b+2) (circuitCount p)| < a
  let Q := fun p : Pairing n r => fullVirial p ≤ x
  let R := fun (z : ℝ) (p : Pairing n r) => virialPrefix r (b+2) (circuitCount p) ≤ z
  have h₆ := simpleProb_inter_le hn P (R (x-a)) Q (by
    intro p _ hp hq
    unfold P at hp
    unfold R at hq
    unfold Q
    linarith only [hq,(abs_lt.mp hp).2])
  have h₇ := simpleProb_inter_le hn P Q (R (x+a)) (by
    intro p _ hp hq
    unfold P at hp
    unfold Q at hq
    unfold R
    linarith only [hq,(abs_lt.mp hp).1])
  change 1-δ/3 < simpleProb n r P at h
  change virialCDF r (x-a) - δ/3 < finiteVirialCDF r (b+2) (x-a) at h₂
  change finiteVirialCDF r (b+2) (x+a) < virialCDF r (x+a) + δ/3 at h₃
  change finiteVirialCDF r (b+2) (x-a) - δ/3 < simpleProb n r (R (x-a)) at h₄
  change simpleProb n r (R (x+a)) < finiteVirialCDF r (b+2) (x+a) + δ/3 at h₅
  change virialCDF r (x-a) - δ < simpleProb n r Q ∧
    simpleProb n r Q < virialCDF r (x+a) + δ
  constructor <;> linarith only [h,h₂,h₃,h₄,h₅,h₆,h₇]

/-- Weak convergence in the uniform labelled graph model at each continuity
point of the infinite-prefix Poisson maximum distribution. -/
theorem virial_distribution (hr : 3 ≤ r) {x : ℝ} (hx : ContinuousAt (virialCDF r) x) :
    Tendsto (fun n => graphVirialCDF n r x) atTop (𝓝 (virialCDF r x)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have he' : 0 < ε/2 := by positivity
  obtain ⟨d,hd,h⟩ := Metric.continuousAt_iff.mp hx (ε/2) he'
  let a := d/2
  have ha : 0 < a := by unfold a; positivity
  have hl := h (show dist (x-a) x < d by
    rw [Real.dist_eq, show x-a-x = -a by ring, abs_neg, abs_of_pos ha]
    unfold a
    linarith)
  have hu := h (show dist (x+a) x < d by
    rw [Real.dist_eq, show x+a-x = a by ring, abs_of_pos ha]
    unfold a
    linarith)
  rw [Real.dist_eq,abs_lt] at hl hu
  filter_upwards [virialCDF_bounds hr x ha he'] with n hn
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [hn.1,hn.2,hl.1,hu.2]

end Inventory
end Virial.RandomMatching
