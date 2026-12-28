import Virial.RandomVirialDistribution
import Virial.RandomVirialAtoms

/-!
# Exact stabilization of the virial maximum

At order two a simple graph has a deterministic strictly positive term.
The weighted tail and the growing approximation put every later term
strictly below it, uniformly through the logarithmic cutoff. Consequently
two sufficiently long fixed prefixes agree with high probability.
-/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inventory

variable {r n m b : ℕ}

private theorem prefix_stable (hr : 3 ≤ r) (hb : 2 ≤ b) (hm : b ≤ m)
    {p : Pairing n r} (hp : SimplePair p)
    (h : ∀ j, b < j → j ≤ m →
      virialWeight r j * |cycleTarget r (circuitCount p) j| ≤ virialFloor r) :
    virialPrefix r b (circuitCount p) = virialPrefix r m (circuitCount p) := by
  let f := fun j => virialWeight r j * |cycleTarget r (circuitCount p) j|
  obtain ⟨i,hi,hib,he,hu⟩ := orderMax_attained hb f
  obtain ⟨j,hj,hjm,he',hu'⟩ := orderMax_attained (hb.trans hm) f
  change orderMax b f = orderMax m f
  apply le_antisymm
  · rw [he,he']
    exact hu' i hi (hib.trans hm)
  · rw [he']
    by_cases ht : j ≤ b
    · rw [he]
      exact hu j hj ht
    · exact (h j (by omega) hjm).trans (virialPrefix_floor_simple hr hb hp)

private theorem term_small {p : Pairing n r} (hr : 3 ≤ r) {l j : ℕ}
    (hj : 2 ≤ j) (hjl : j ≤ l) (hln : l ≤ n)
    {S M u : ℝ} (hS : 1 < S) (hu : 0 < u) (hb : (j:ℝ)^3 ≤ u * S^j)
    (hw : wt n S (sampleLog p) ≤ M)
    (hd : (l:ℝ)^3 * inventoryDistance l p < virialFloor r/2) (hx : u*M ≤ virialFloor r/2) :
    virialWeight r j * |cycleTarget r (circuitCount p) j| ≤ virialFloor r := by
  let A := coeff n (sampleLog p) j
  let B := cycleTarget r (circuitCount p) j
  have ht := zero_lt_one.trans hS
  have h₁ : |A-B| ≤ inventoryDistance l p := abs_le_truncMass hjl
    (fun k => coeff n (sampleLog p) k - cycleTarget r (circuitCount p) k)
  have h₂ : S^j * |A| ≤ M := by
    refine le_trans ?_ hw
    exact single_le_sum (f := fun k => S^k * |coeff n (sampleLog p) k|) (fun _ _ => by positivity)
      (mem_range_succ_iff.mpr (hjl.trans hln))
  have h₃ : (j:ℝ)^3 * |A| ≤ virialFloor r/2 := by
    refine (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₂ hu.le).trans hx
  have h₄ : (j:ℝ)^3 * |A-B| < virialFloor r/2 :=
    (mul_le_mul (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hjl) 3)
      h₁ (abs_nonneg _) (by positivity)).trans_lt hd
  have h₅ : |B| ≤ |A| + |A-B| := by
    simpa only [sub_sub_cancel] using (abs_sub A (A-B))
  exact (mul_le_mul (virialWeight_bound hr hj) h₅ (abs_nonneg _) (by positivity)).trans
    (by rw [mul_add]; linarith only [h₃,h₄])

theorem virial_stable (hr : 3 ≤ r) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ b : ℕ in atTop, ∀ m : ℕ, b ≤ m → ∀ᶠ n : ℕ in atTop,
      1-δ < simpleProb n r (fun p =>
        virialPrefix r b (circuitCount p) = virialPrefix r m (circuitCount p)) := by
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hq := Real.log_pos (by linarith : 1 < (r:ℝ)-1)
  obtain ⟨c,hc,hc'⟩ := exists_between (by positivity : (0:ℝ) < 1 / Real.log ((r:ℝ)-1))
  let S : ℝ := 101/100
  have hS : 1 < S := by norm_num [S]
  have hS' := zero_lt_one.trans hS
  obtain ⟨K,_,hK⟩ := logarithmic_inventory hr hc hc' (by positivity : 0 < δ/2)
  obtain ⟨M,hM,hg⟩ := residual_tight hr hS.le (by norm_num [S]) (δ/2) (by positivity)
  let u := virialFloor r / 2 / (M+1)
  have hv := virialFloor_pos hr
  have hu : 0 < u := by unfold u; positivity
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 3 hS
  obtain ⟨b₀,hb₀⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hu))
  have hs := (logCut_pow_div hc 7).const_mul K
  rw [mul_zero] at hs
  filter_upwards [eventually_ge_atTop (max 2 b₀)] with b hb
  intro m hm
  filter_upwards [eventually_ge_atTop r,hK,hg,(logCut_grows hc).eventually
    (eventually_ge_atTop m),hs.eventually (gt_mem_nhds (by positivity : 0 < virialFloor r/2)),
    smallCut_eventually r hc] with n hn h₁ h₂ hml hx hs'
  let l := logCut c n
  have hln : l ≤ n := by have h := hs'.half; unfold l; omega
  let P := fun p : Pairing n r => inventoryDistance l p ≤ K * prefixRate n l
  let Q := fun A : Adj n => wt n S (residual n r (matchingCount A)) ≤ M
  let T := fun p : Pairing n r =>
    virialPrefix r b (circuitCount p) = virialPrefix r m (circuitCount p)
  have hh := simpleProb_inter_le hn P (fun p => Q (pairGraph p)) T (by
    intro p hp hP hQ
    apply prefix_stable hr (by omega) hm hp
    intro j hj hjm
    have hb' : (j:ℝ)^3 ≤ u * S^j :=
      (div_le_iff₀ (by positivity)).mp (hb₀ j (by omega)).le
    refine term_small hr (by omega) (hjm.trans hml) hln hS hu hb' hQ ?_ ?_
    · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ (l:ℝ)^3)) ?_
      change (l:ℝ)^3 * (K * prefixRate n l) < virialFloor r/2
      rw [show (l:ℝ)^3 * (K * prefixRate n l) = K * ((l:ℝ)^7/n) by unfold prefixRate; ring]
      exact hx
    · refine (mul_le_mul_of_nonneg_left (lt_add_one M).le hu.le).trans_eq ?_
      exact div_mul_cancel₀ _ (by positivity))
  have h₂' : 1-δ/2 < simpleProb n r (fun p => Q (pairGraph p)) := by
    rw [simpleProb,pairing_conditional hn Q]
    exact h₂
  change 1-δ/2 < simpleProb n r P at h₁
  change 1-δ < simpleProb n r T
  linarith only [h₁,h₂',hh]

def finiteVirialEvent (r m : ℕ) (P : ℝ → Prop) : ℝ :=
  poissonEvent r (fun v : Vector m => P (virialPrefix r m (extend v)))

theorem stable_events (hr : 3 ≤ r) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ b : ℕ in atTop, ∀ m : ℕ, b ≤ m → ∀ P : ℝ → Prop,
      |finiteVirialEvent r m P - finiteVirialEvent r b P| < δ := by
  have hd' : 0 < δ/3 := by positivity
  filter_upwards [eventually_ge_atTop 2,virial_stable hr hd'] with b hb h
  intro m hm P
  obtain ⟨n,hn,h₁,h₂,h₃⟩ := ((eventually_ge_atTop r).and
    ((h m hm).and ((fixed_event_bound hr hb hd').and
      (fixed_event_bound hr (hb.trans hm) hd')))).exists
  let A := fun p : Pairing n r => virialPrefix r b (circuitCount p)
  let B := fun p : Pairing n r => virialPrefix r m (circuitCount p)
  let E := fun p => A p = B p
  have h₄ := h₂ (fun v => P (virialPrefix r b (extend v)))
  have h₅ := h₃ (fun v => P (virialPrefix r m (extend v)))
  simp only [virialPrefix_extend] at h₄ h₅
  have h₆ := simpleProb_inter_le hn E (fun p => P (A p)) (fun p => P (B p))
    (fun _ _ he hp => Eq.mp (congrArg P he) hp)
  have h₇ := simpleProb_inter_le hn E (fun p => P (B p)) (fun p => P (A p))
    (fun _ _ he hp => Eq.mpr (congrArg P he) hp)
  change 1-δ/3 < simpleProb n r E at h₁
  change |simpleProb n r (fun p => P (A p)) - finiteVirialEvent r b P| < δ/3 at h₄
  change |simpleProb n r (fun p => P (B p)) - finiteVirialEvent r m P| < δ/3 at h₅
  rw [abs_lt] at h₄ h₅ ⊢
  constructor <;> linarith only [h₁,h₄.1,h₄.2,h₅.1,h₅.2,h₆,h₇]

def virialEvent (r : ℕ) (P : ℝ → Prop) : ℝ :=
  limUnder atTop (fun m => finiteVirialEvent r m P)

theorem virialEvent_limit (hr : 3 ≤ r) (P : ℝ → Prop) :
    Tendsto (fun m => finiteVirialEvent r m P) atTop (𝓝 (virialEvent r P)) := by
  have hc : CauchySeq (fun m => finiteVirialEvent r m P) := by
    refine Metric.cauchySeq_iff.mpr fun ε he => ?_
    obtain ⟨b,hb⟩ := (stable_events hr (by positivity : 0 < ε/2)).exists
    refine ⟨b,fun i hi j hj => ?_⟩
    rw [Real.dist_eq]
    exact (abs_sub_le _ (finiteVirialEvent r b P) _).trans_lt
      (by rw [abs_sub_comm _ (finiteVirialEvent r j P)]; linarith only [hb i hi P,hb j hj P])
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  rwa [virialEvent,hx.limUnder_eq]

theorem virialEvent_cdf (hr : 3 ≤ r) (x : ℝ) :
    virialEvent r (fun y => y ≤ x) = virialCDF r x := by
  have ht : Tendsto (fun b : ℕ => b+2) atTop atTop :=
    tendsto_atTop.2 (fun i => (eventually_ge_atTop i).mono (fun _ h => by omega))
  exact tendsto_nhds_unique ((virialEvent_limit hr (fun y => y ≤ x)).comp ht)
    (finiteVirialCDF_tendsto hr x)

theorem virialEvent_uniform (hr : 3 ≤ r) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ b : ℕ in atTop, ∀ P : ℝ → Prop,
      |virialEvent r P - finiteVirialEvent r b P| ≤ δ := by
  filter_upwards [stable_events hr hd] with b hb
  intro P
  exact le_of_tendsto ((virialEvent_limit hr P).sub_const _).abs
    ((eventually_ge_atTop b).mono fun m hm => (hb m hm P).le)

end Virial.RandomMatching.Inventory
