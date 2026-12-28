import Virial.RandomReversePrefix
import Virial.RandomCleanLog
import Virial.RandomLattice

/-!
# Logarithmic-order approximation by cycle counts

The actual cycle inventory gives an unconditional approximation in the uniform
simple pairing law. A coupling to another inventory need only agree with it
with probability tending to one. The latter statement does not construct the
Poisson coupling.
-/
noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Classical
namespace Virial.RandomMatching
open Excess
variable {n m r : ℕ}

theorem mean_bias (hr : 3 ≤ r) (h : SmallCut n r m) :
    truncMass m (fun j => composedColumn n r 0 j - psVector (composedMean r) j) ≤
      meanConstant r * prefixRate n m := by
  have hp : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hq : 0 < (r:ℝ)-1 := by linarith
  have hm : (1:ℝ) ≤ m := by exact_mod_cast h.start
  have hmn := h.half
  have ht := pull_mass hr m (recoverMean n r - PowerSeries.mk (occSeries r))
  unfold truncMass psVector at ht
  simp only [map_sub,PowerSeries.coeff_mk] at ht
  simp only [truncMass,psVector,composedColumn_zero,composedMean]
  refine ht.trans ?_
  calc
    _ ≤ ∑ _j ∈ range (m+1), (48*(r:ℝ)^2+2) * ((m:ℝ)^3/n) := by
      refine sum_le_sum fun j hj => ?_
      have hjm := mem_range_succ_iff.mp hj
      have h₁ : (j:ℝ)^2/n ≤ (m:ℝ)^2/n := by gcongr
      have h₂ : Excess.loss n r j ≤ Excess.loss n r m := by unfold Excess.loss; gcongr
      have hb := (finite_excess hr h.size (by omega : j ≤ n)
        (h₁.trans h.collision) (h₂.trans h.layer)).2
      rw [div_le_iff₀ (pow_pos hq j)]
      refine hb.trans (mul_le_mul_of_nonneg_right ?_ (pow_pos hq j).le)
      have h₃ : (m:ℝ)^2/n ≤ (m:ℝ)^3/n :=
        div_le_div_of_nonneg_right (pow_le_pow_right₀ hm (by decide : 2 ≤ 3)) (by positivity)
      refine (add_le_add (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 12))
        (mul_le_mul_of_nonneg_left (h₁.trans h₃) (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
      unfold Excess.loss
      ring
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add_one]
      refine (mul_le_mul_of_nonneg_right (by linarith : (m:ℝ)+1 ≤ 2*m) (by positivity)).trans_eq ?_
      unfold meanConstant prefixRate
      ring

theorem uniform_column_error (hr : 3 ≤ r) (h : SmallCut n r m) :
    ColumnError n r m (columnConstant r * prefixRate n m) := by
  have hb := mean_bias hr h
  have hm : (1:ℝ) ≤ m := by exact_mod_cast h.start
  have hmc : meanConstant r * prefixRate n m ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 24*r))
      (by unfold prefixRate; positivity : 0 ≤ prefixRate n m)).trans h.error
  have h₀ : truncMass m (composedColumn n r 0) ≤ 3 * (m:ℝ) := by
    have hh := truncMass_add m (fun j => composedColumn n r 0 j - psVector (composedMean r) j)
      (psVector (composedMean r))
    simp only [sub_add_cancel] at hh
    linarith only [hh,hb,hmc,composed_mean_bound hr m,hm]
  intro s hs
  refine (composedColumn_perturbation hr h.size h.half h.column hb hs).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₀ (by positivity))).trans ?_
  rw [columnConstant,add_mul]
  apply add_le_add le_rfl
  have hh : (m:ℝ)^3 ≤ (m:ℝ)^4 := pow_le_pow_right₀ hm (by decide)
  unfold prefixRate
  calc
    _ = 24 * (r:ℝ) * ((m:ℝ)^3/n) := by ring
    _ ≤ _ := by gcongr

end Virial.RandomMatching

namespace Virial.RandomMatching
variable {n r m : ℕ} {p : Pairing n r}

theorem reverse_prefix_exp (hr : 3 ≤ r) (h : SmallCut n r m) (hp : SimplePair p)
    (hc : Clean p m) {c : ℕ → ℝ} (ha : ∀ k, k ≤ m → c k = circuitCount p k)
    {M : ℝ} (hM : truncMass m (coeff n (sampleLog p)) ≤ M) :
    truncMass m (fun j => seriesExp (cycleTarget r c) j - seriesExp (coeff n (sampleLog p)) j) ≤
      (2 * columnConstant r * Real.exp M + 2 * Real.exp (2*M)) * prefixRate n m := by
  have hm : m ≤ n := by have := h.half; omega
  have hε : 0 ≤ columnConstant r * prefixRate n m := by
    unfold columnConstant meanConstant prefixRate
    positivity
  let B := coeff n (pairRatio p)
  let A := cycleTarget r c
  let D := psVector (composedMean r)
  have hb : truncMass m B ≤ Real.exp M :=
    (sampleExp_bound hr hm hp).trans (Real.exp_le_exp.mpr hM)
  have h₁ : truncMass m (fun j => truncConv (seriesExp A) D j - truncConv B D j) ≤
      columnConstant r * prefixRate n m * Real.exp M := by
    have ht := column_transport B (uniform_column_error hr h)
    refine le_trans (le_of_eq ?_) (ht.trans (mul_le_mul_of_nonneg_left hb hε))
    refine truncMass_congr fun j hj => ?_
    exact congrArg (fun x => x - truncConv B D j) (clean_expansion hr hm hc ha j hj).symm
  have h₂ := (truncMass_inv_cancel m (seriesExp A) B (composedMean_const hr)
    (composed_inverse_bound hr m)).trans (mul_le_mul_of_nonneg_left h₁ (by norm_num))
  have h₃ : truncMass m (fun j => B j - seriesExp (coeff n (sampleLog p)) j) ≤
      2 * prefixRate n m * Real.exp (2*M) := by
    have ht := grid_exp_defect h.size hm (sampleLog p) (sampleLog_zero p)
    refine le_trans (le_of_eq ?_) (ht.trans ?_)
    · refine truncMass_congr fun j hj => ?_
      exact congrArg (fun x => x - seriesExp (coeff n (sampleLog p)) j)
        (simple_exp_eq hr hp (hj.trans hm)).symm
    · have hp₀ : 2 * (m:ℝ)^2 / n ≤ 2 * prefixRate n m := by
        have hm₀ : (1:ℝ) ≤ m := by exact_mod_cast h.start
        rw [mul_div_assoc,prefixRate]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (pow_le_pow_right₀ hm₀ (by decide : 2 ≤ 4)) (by positivity))
          (by norm_num)
      exact mul_le_mul hp₀ (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
        (by unfold prefixRate; positivity)
  exact ((truncMass_triangle m (seriesExp A) B _).trans (add_le_add h₂ h₃)).trans_eq (by ring)

/-- A pointwise inequality on the original simple graph. No count-distribution
hypothesis is used. The vector c can be the measured cycle counts themselves. -/
theorem matching_prefix_bound (hr : 3 ≤ r) (h : SmallCut n r m) (hp : SimplePair p)
    (hc : Clean p m) {c : ℕ → ℝ} (ha : ∀ k, k ≤ m → c k = circuitCount p k)
    {M : ℝ} (hM : truncMass m (coeff n (sampleLog p)) ≤ M)
    (hs : prefixConstant r M * prefixRate n m ≤ 1/2) :
    truncMass m (fun j => coeff n (sampleLog p) j - cycleTarget r c j) ≤
      2 * prefixConstant r M * prefixRate n m := by
  have hz : coeff n (sampleLog p) 0 = 0 := by simp [coeff,diff,sampleLog_zero]
  have h₁ := reverse_prefix_exp hr h hp hc ha hM
  have he : 0 ≤ (2 * columnConstant r * Real.exp M + 2 * Real.exp (2*M)) * prefixRate n m :=
    (truncMass_nonneg _ _).trans h₁
  have h₂ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hM) he
  rw [mul_right_comm _ (prefixRate n m) (Real.exp M)] at h₂
  have h₃ := reverse_log_stability (cycleTarget_zero r c) hz h₁ (h₂.trans hs)
  refine le_trans (le_of_eq ?_) (h₃.trans
    ((mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_))
  · unfold truncMass
    exact sum_congr rfl fun _ _ => abs_sub_comm _ _
  · unfold prefixConstant
    ring

end Virial.RandomMatching

namespace Virial.RandomMatching

def simpleProb (n r : ℕ) (P : Pairing n r → Prop) : ℝ :=
  pairingFraction n r (fun p => SimplePair p ∧ P p) / pairingFraction n r SimplePair

def prefixDistance {n r : ℕ} (m : ℕ) (p : Pairing n r) (z : ℕ → ℝ) : ℝ :=
  truncMass m (fun j => coeff n (sampleLog p) j - cycleTarget r z j)

def inventoryDistance {n r : ℕ} (m : ℕ) (p : Pairing n r) : ℝ :=
  prefixDistance m p (circuitCount p)

variable {n r : ℕ} {c : ℝ}

theorem simpleProb_inter_le (hrn : r ≤ n) (P Q T : Pairing n r → Prop)
    (h : ∀ p, SimplePair p → P p → Q p → T p) :
    simpleProb n r P + simpleProb n r Q ≤ simpleProb n r T + 1 := by
  let F := fun R : Pairing n r → Prop => eventSet univ (fun p => SimplePair p ∧ R p)
  have hu : F P ∪ F Q ⊆ eventSet univ SimplePair := by
    intro p hp
    simp only [F,mem_union,mem_eventSet] at hp ⊢
    tauto
  have hi : F P ∩ F Q ⊆ F T := by
    intro p hp
    simp only [F,mem_inter,mem_eventSet] at hp ⊢
    exact ⟨hp.1.1,hp.1.2.1,h p hp.1.2.1 hp.1.2.2 hp.2.2.2⟩
  have hh : (F P).card + (F Q).card ≤ (F T).card + (eventSet univ (@SimplePair n r)).card := by
    rw [← card_union_add_card_inter, Nat.add_comm]
    exact Nat.add_le_add (card_le_card hi) (card_le_card hu)
  have hp := simplicity_pos hrn
  unfold simpleProb
  rw [← add_div, ← div_self hp.ne', ← add_div]
  refine div_le_div_of_nonneg_right ?_ hp.le
  unfold pairingFraction
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (by positivity)

theorem prefixDistance_congr {m : ℕ} {p : Pairing n r} {z : ℕ → ℝ}
    (hz : ∀ k, k ≤ m → z k = circuitCount p k) :
    prefixDistance m p z = inventoryDistance m p := by
  refine truncMass_congr fun j hj => ?_
  apply congrArg (fun x => coeff n (sampleLog p) j - x)
  unfold cycleTarget logPull
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have h := hz (i+1) (by omega)
  rw [cycleLog,cycleLog,h]
  exact congrArg (fun x => _ * (circuitCount p (i+1) - center r (i+1) + x))
    (sum_congr rfl fun d hd => by rw [hz d (by rw [mem_range] at hd; omega)])

/-- The coefficient vector of the actual graph is approximated by the
centered logarithmic cycle expansion, at a rate uniform over a growing prefix. -/
theorem logarithmic_inventory (hr : 3 ≤ r) (hc : 0 < c)
    (hu : c < 1 / Real.log ((r : ℝ)-1)) {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, 1-δ < simpleProb n r
      (fun p => inventoryDistance (logCut c n) p ≤ K * prefixRate n (logCut c n)) := by
  obtain ⟨M,_,ht⟩ := residual_tight hr (by norm_num : (1:ℝ) ≤ 1)
    (by norm_num) (δ/2) (by positivity)
  refine ⟨2 * prefixConstant r M, mul_pos (by norm_num) (prefixConstant_pos _ _), ?_⟩
  have hh := (clean_log_simple hr hc hu).eventually
    (lt_mem_nhds (by linarith : 1-δ/2 < 1))
  filter_upwards [eventually_ge_atTop r, ht, hh, smallCut_eventually r hc,
    prefixConstant_small r M hc] with n hn h₁ h₂ h₃ h₄
  let P := fun A : Adj n => wt n 1 (residual n r (matchingCount A)) ≤ M
  let Q := fun p : Pairing n r => Clean p (logCut c n)
  let T := fun p : Pairing n r => inventoryDistance (logCut c n) p ≤
    2 * prefixConstant r M * prefixRate n (logCut c n)
  have h₅ := simpleProb_inter_le hn (fun p => P (pairGraph p)) Q T (by
    intro p hp hw hq
    have hm := h₃.half
    exact matching_prefix_bound hr h₃ hp hq (fun _ _ => rfl)
      ((truncMass_le_wt (by omega : logCut c n ≤ n) _).trans hw) h₄)
  have ht' : 1-δ/2 < simpleProb n r (fun p => P (pairGraph p)) := by
    rw [simpleProb,pairing_conditional hn P]
    exact h₁
  change 1-δ/2 < simpleProb n r Q at h₂
  change 1-δ < simpleProb n r T
  linarith only [h₅,ht',h₂]

/-- Transfer under any coupling, including on varying probability spaces.
Only the simple pairing marginal and agreement on the prefix are needed. -/
theorem logarithmic_coupling_transfer (hr : 3 ≤ r) (hc : 0 < c)
    (hu : c < 1 / Real.log ((r : ℝ)-1))
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (p : ∀ n, Ω n → Pairing n r) (z : ∀ n, Ω n → ℕ → ℝ)
    (hp : ∀ᶠ n : ℕ in atTop, ∀ P : Pairing n r → Prop,
      MeasurableSet {ω | P (p n ω)} ∧ (μ n).real {ω | P (p n ω)} = simpleProb n r P)
    (ha : Tendsto (fun n => (μ n).real
      {ω | ¬ ∀ k, k ≤ logCut c n → z n ω k = circuitCount (p n ω) k}) atTop (𝓝 0))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, (μ n).real
      {ω | K * prefixRate n (logCut c n) < prefixDistance (logCut c n) (p n ω) (z n ω)} < δ := by
  obtain ⟨K,hK,hg⟩ := logarithmic_inventory hr hc hu (by positivity : 0 < δ/2)
  refine ⟨K,hK,?_⟩
  filter_upwards [hp,hg,ha.eventually (gt_mem_nhds (by positivity : 0 < δ/2))] with n hn h₁ h₂
  let P := fun x : Pairing n r => inventoryDistance (logCut c n) x ≤ K * prefixRate n (logCut c n)
  let G := {ω | K * prefixRate n (logCut c n) < prefixDistance (logCut c n) (p n ω) (z n ω)}
  let E := {ω | ¬ ∀ k, k ≤ logCut c n → z n ω k = circuitCount (p n ω) k}
  have hi : G ⊆ {ω | P (p n ω)}ᶜ ∪ E := by
    intro ω hx
    by_cases hω : ∀ k, k ≤ logCut c n → z n ω k = circuitCount (p n ω) k
    · left
      change K * prefixRate n (logCut c n) < prefixDistance _ _ _ at hx
      rw [prefixDistance_congr hω] at hx
      exact not_le.mpr hx
    · exact Or.inr hω
  have hh : (μ n).real G ≤ (μ n).real {ω | P (p n ω)}ᶜ + (μ n).real E :=
    (measureReal_mono hi).trans (measureReal_union_le _ _)
  rw [probReal_compl_eq_one_sub (hn P).1, (hn P).2] at hh
  change 1-δ/2 < simpleProb n r P at h₁
  change (μ n).real E < δ/2 at h₂
  change (μ n).real G < δ
  linarith only [h₁,h₂,hh]

end Virial.RandomMatching

/-! The unweighted prefix error transfers to the critical weight. The extra
factor j dominates the order normalization j^(3/4) at every positive order. -/
open Finset Filter Topology MeasureTheory
namespace Virial.RandomMatching

def criticalRadius (r : ℕ) : ℝ := 1 / latticeTheta r

def weightedPrefix {n r : ℕ} (m : ℕ) (p : Pairing n r) (z : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (m+1), (j:ℝ) * criticalRadius r ^ j *
    |coeff n (sampleLog p) j - cycleTarget r z j|

variable {n m r : ℕ} {c : ℝ}

theorem criticalRadius_bounds (hr : 3 ≤ r) :
    1 < criticalRadius r ∧ criticalRadius r ^ 2 < (r:ℝ)-1 := by
  have hr' : 2 < (r:ℝ) := by exact_mod_cast (show 2 < r by omega)
  have hp := latticeTheta_pos hr'
  have hq : 1 < (r:ℝ)-1 := by linarith
  have hs := Real.sq_sqrt (show 0 ≤ (r:ℝ)-1 by linarith)
  have h₁ : 1 < Real.sqrt ((r:ℝ)-1) := by nlinarith [Real.sqrt_nonneg ((r:ℝ)-1)]
  have h₂ : criticalRadius r < Real.sqrt ((r:ℝ)-1) := by
    rw [criticalRadius,latticeTheta,one_div,inv_div,div_lt_iff₀ (by positivity)]
    nlinarith
  have ht : 1 < criticalRadius r := (one_lt_div hp).mpr (latticeTheta_lt_one hr')
  exact ⟨ht,by nlinarith⟩

theorem weightedPrefix_le (hr : 3 ≤ r) (m : ℕ) (p : Pairing n r) (z : ℕ → ℝ) :
    weightedPrefix m p z ≤ (m:ℝ) * criticalRadius r ^ m * prefixDistance m p z := by
  have hp := (criticalRadius_bounds hr).1
  rw [weightedPrefix,prefixDistance,truncMass,mul_sum]
  refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hjm := mem_range_succ_iff.mp hj
  exact mul_le_mul (Nat.cast_le.mpr hjm) (pow_le_pow_right₀ hp.le hjm)
    (pow_nonneg (zero_le_one.trans hp.le) _) (Nat.cast_nonneg m)

theorem weighted_cutoff_small (hr : 3 ≤ r) (hc : 0 < c)
    (hu : c < 1 / Real.log ((r:ℝ)-1)) (K : ℝ) (hK : 0 < K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : Pairing n r, ∀ z,
      prefixDistance (logCut c n) p z ≤ K * prefixRate n (logCut c n) →
      Real.sqrt n * weightedPrefix (logCut c n) p z < ε := by
  have hp := (criticalRadius_bounds hr).1
  have hq := (criticalRadius_bounds hr).2
  have hv : 1 < (r:ℝ)-1 := by
    have h : (3:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have ht := (logCut_geometric hc hv hu 10).const_mul (K^2)
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (gt_mem_nhds (pow_pos he 2))]
    with n hn hh
  intro p z hz
  let m := logCut c n
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have ht' : 0 < criticalRadius r := zero_lt_one.trans hp
  let X := Real.sqrt n * ((m:ℝ) * criticalRadius r ^ m * (K * prefixRate n m))
  have hs : X^2 ≤ K^2 * ((m:ℝ)^10 * ((r:ℝ)-1)^m / n) := by
    calc
      X^2 = K^2 * ((m:ℝ)^10 * (criticalRadius r ^ 2)^m / n) := by
        unfold X prefixRate
        rw [mul_pow,Real.sq_sqrt hn'.le, ← pow_mul, Nat.mul_comm 2, pow_mul]
        field_simp
        <;> ring
      _ ≤ _ := by gcongr
  have hx : X < ε := by nlinarith only [hs.trans_lt hh, he]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((weightedPrefix_le hr m p z).trans
    (mul_le_mul_of_nonneg_left hz (by positivity))) (Real.sqrt_nonneg _)) hx

/-- The critical weighted discrepancy is little-o in probability of n^(-1/2)
under the actual simple pairing law. -/
theorem weighted_inventory (hr : 3 ≤ r) (hc : 0 < c)
    (hu : c < 1 / Real.log ((r:ℝ)-1)) {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 1-δ < simpleProb n r (fun p =>
      Real.sqrt n * weightedPrefix (logCut c n) p (circuitCount p) < ε) := by
  obtain ⟨K,hK,hg⟩ := logarithmic_inventory hr hc hu hd
  filter_upwards [hg,weighted_cutoff_small hr hc hu K hK he] with n hn ht
  refine hn.trans_le (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity))
    (by unfold pairingFraction; positivity))
  intro p hp
  obtain ⟨ha,hs,hb⟩ := mem_eventSet.mp hp
  exact mem_eventSet.mpr ⟨ha,hs,ht p _ hb⟩

end Virial.RandomMatching

/-! Approximation of the full scaled maximum by observed cycles, retaining
the finite reference denominator through the growing cutoff. -/

open Filter Topology Finset
namespace Virial.RandomMatching

variable {n m k r : ℕ} {c : ℝ}

def inventoryMaximum (m : ℕ) (p : Pairing n r) : ℝ :=
  orderMax m (fun k => (n:ℝ) *
    (|cycleTarget r (circuitCount p) k| / coeff n (uRef n r) k))

def fullVirial (p : Pairing n r) : ℝ :=
  (n:ℝ) * maxError n (virialSeq (matchingCount (pairGraph p))) (uRef n r)

theorem virial_substitution (hr : 3 ≤ r) (p : Pairing n r) (hm : m ≤ n)
    (hk : 2 ≤ k) (hkm : k ≤ m) :
    |scaledVirial n r (sampleLog p) k -
      (n:ℝ) * (|cycleTarget r (circuitCount p) k| / coeff n (uRef n r) k)| ≤
      (m:ℝ)^3 * inventoryDistance m p := by
  let A := coeff n (sampleLog p)
  let B := cycleTarget r (circuitCount p)
  let G := fun j => A j - B j
  have hkn := hkm.trans hm
  have hu := coeff_margin_pos (by omega : 2 ≤ r) hk hkn (Or.inr rfl)
  have h := scaledVirial_bound (by omega : 2 ≤ r) hk hkn (gridLift n n G)
  rw [scaledVirial,orderError,gridLift_coeff le_rfl G hkn] at h
  change |(n:ℝ) * (|A k| / coeff n (uRef n r) k) -
    (n:ℝ) * (|B k| / coeff n (uRef n r) k)| ≤ _
  rw [← mul_sub, ← sub_div, abs_mul, Nat.abs_cast, abs_div, abs_of_pos hu]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (abs_abs_sub_abs_le _ _)
    hu.le) (Nat.cast_nonneg n)).trans (h.trans ?_)
  exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hkm) _)
    (abs_le_truncMass hkm G) (abs_nonneg _) (by positivity)

theorem inventory_maximum_bound (hr : 3 ≤ r) {p : Pairing n r} (hp : SimplePair p)
    (h₂ : 2 ≤ m) (hm : m ≤ n) {ε : ℝ} (he : 0 < ε)
    (hd : (m:ℝ)^3 * inventoryDistance m p < ε)
    (ht : ∀ j, m < j → j ≤ n → scaledVirial n r (sampleLog p) j < ε) :
    |fullVirial p - inventoryMaximum m p| < ε := by
  let f := sampleLog p
  let g := fun k => (n:ℝ) * (|cycleTarget r (circuitCount p) k| / coeff n (uRef n r) k)
  have h₀ : 2 ≤ r := by omega
  obtain ⟨j,hj,hjn,ha,h⟩ := orderMax_attained (h₂.trans hm) (orderError n f (uRef n r))
  obtain ⟨k,hk,hkm,hb,h'⟩ := orderMax_attained h₂ g
  have hf : fullVirial p = scaledVirial n r f j := by
    have hx := matching_maxima (h₂.trans hm) h₀
      (matchingCount_pos (by omega) (simplePair_iff_regular.mp hp))
    rw [fullVirial,hx.2]
    exact congrArg (fun x => (n:ℝ)*x) ha
  have hg : inventoryMaximum m p = g k := hb
  have hu : 0 ≤ g k :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (abs_nonneg _)
      (coeff_margin_pos h₀ hk (hkm.trans hm) (Or.inr rfl)).le)
  have hx (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ m) :
      |scaledVirial n r f i - g i| < ε := (virial_substitution hr p hm hi hi').trans_lt hd
  rw [hf,hg,abs_lt]
  constructor
  · have hi : scaledVirial n r f k ≤ scaledVirial n r f j :=
      mul_le_mul_of_nonneg_left (h k hk (hkm.trans hm)) (Nat.cast_nonneg n)
    linarith only [hi,(abs_lt.mp (hx k hk hkm)).1]
  · by_cases hj' : j ≤ m
    · linarith only [h' j hj hj',(abs_lt.mp (hx j hj hj')).2]
    · have hu' : scaledVirial n r f j < ε := ht j (lt_of_not_ge hj') hjn
      linarith only [hu,hu']

/-- The true, untruncated virial error is approximated to o(1/n) by a statistic
of the cycles through c log n, with no independent-Poisson assumption. -/
theorem virial_inventory_approximation (hr : 3 ≤ r) (hc : 0 < c)
    (hu : c < 1 / Real.log ((r:ℝ)-1)) {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 1-δ < simpleProb n r (fun p =>
      |fullVirial p - inventoryMaximum (logCut c n) p| < ε) := by
  obtain ⟨K,_,hK⟩ := logarithmic_inventory hr hc hu (by positivity : 0 < δ/2)
  obtain ⟨b,hb,ht⟩ := virial_tail_tight hr le_rfl (by norm_num) he (by positivity : 0 < δ/2)
  have hs := (logCut_pow_div hc 7).const_mul K
  rw [mul_zero] at hs
  filter_upwards [eventually_ge_atTop r, hK, ht, (logCut_grows hc).eventually
    (eventually_ge_atTop b), hs.eventually (gt_mem_nhds he), smallCut_eventually r hc]
    with n hn h₁ h₂ hm hx hs'
  let m := logCut c n
  have hmn : m ≤ n := by have h := hs'.half; unfold m; omega
  let P := fun p : Pairing n r => inventoryDistance m p ≤ K * prefixRate n m
  let Q := fun A : Adj n =>
    ∑ j ∈ Icc b n, (1:ℝ)^j * scaledVirial n r (residual n r (matchingCount A)) j < ε
  let T := fun p : Pairing n r => |fullVirial p - inventoryMaximum m p| < ε
  have hh := simpleProb_inter_le hn P (fun p => Q (pairGraph p)) T (by
    intro p hp hP hQ
    apply inventory_maximum_bound hr hp (hb.trans hm) hmn he
    · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ (m:ℝ)^3)) ?_
      change (m:ℝ)^3 * (K * prefixRate n m) < ε
      rw [show (m:ℝ)^3 * (K * prefixRate n m) = K * ((m:ℝ)^7/n) by unfold prefixRate; ring]
      exact hx
    · intro j hj hjn
      have hi (i : ℕ) (hi : i ∈ Icc b n) : 0 ≤ (1:ℝ)^i * scaledVirial n r (sampleLog p) i := by
        obtain ⟨hl,hu'⟩ := mem_Icc.mp hi
        have hh := coeff_margin_pos (by omega : 2 ≤ r) (hb.trans hl) hu' (Or.inr rfl)
        unfold scaledVirial orderError
        positivity
      have hv := single_le_sum hi (mem_Icc.mpr ⟨(show b ≤ m from hm).trans hj.le,hjn⟩)
      rw [one_pow, one_mul] at hv
      exact hv.trans_lt hQ)
  have h₂' : 1-δ/2 < simpleProb n r (fun p => Q (pairGraph p)) := by
    rw [simpleProb,pairing_conditional hn Q]
    exact h₂
  change 1-δ/2 < simpleProb n r P at h₁
  change 1-δ < simpleProb n r T
  linarith only [h₁,h₂',hh]

end Virial.RandomMatching
