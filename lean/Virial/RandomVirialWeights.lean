import Virial.RandomLogCoupling
import Virial.RandomMarginLimits
import Virial.RandomVirialLimit

/-!
# The full virial maximum with limiting weights

The convergence of the inverse margins is uniform after an exponential
discount. This permits replacing the denominator in the growing random
maximum without assuming a law for the cycle counts.
-/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching
variable {n r m k : ℕ} {c R t : ℝ}

def finiteVirialWeight (n r k : ℕ) : ℝ := n / coeff n (uRef n r) k

theorem finiteVirialWeight_limit (hr : 3 ≤ r) (hk : 2 ≤ k) :
    Tendsto (fun n => finiteVirialWeight n r k) atTop (𝓝 (virialWeight r k)) := by
  have hx := scaled_virial_limit (by omega : 2 ≤ r) hk
  have h : Tendsto (fun n : ℕ => coeff n (uRef n r) k / n)
      atTop (𝓝 (virialWeight r k)⁻¹) := by
    rw [virialWeight,inv_div]
    exact hx
  simpa only [inv_div,inv_inv,finiteVirialWeight] using
    h.inv₀ (inv_ne_zero (virialWeight_pos hr hk).ne')

theorem finiteVirialWeight_bound (hr : 3 ≤ r) (hk : 2 ≤ k) (hkn : k ≤ n) :
    finiteVirialWeight n r k ≤ (k:ℝ)^3 := by
  have h := scaledVirial_bound (by omega : 2 ≤ r) hk hkn (gridLift n n (fun _ => 1))
  rw [scaledVirial,orderError,gridLift_coeff le_rfl _ hkn,abs_one,mul_one_div,mul_one] at h
  exact h

theorem virialWeight_bound (hr : 3 ≤ r) (hk : 2 ≤ k) :
    virialWeight r k ≤ (k:ℝ)^3 := by
  exact le_of_tendsto (finiteVirialWeight_limit hr hk)
    ((eventually_ge_atTop k).mono fun _ hn => finiteVirialWeight_bound hr hk hn)

theorem virialWeight_uniform (hr : 3 ≤ r) (hR : 1 < R) (ht : 0 < t) :
    ∀ᶠ n in atTop, ∀ k, 2 ≤ k → k ≤ n →
      |finiteVirialWeight n r k - virialWeight r k| ≤ t * R^k := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 3 hR
  obtain ⟨b,hb⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds ht))
  have hlow : ∀ᶠ n in atTop, ∀ k ∈ Icc 2 b,
      |finiteVirialWeight n r k - virialWeight r k| < t := by
    refine (eventually_all_finset _).mpr fun j hj => ?_
    simpa only [Real.dist_eq] using
      Metric.tendsto_nhds.mp (finiteVirialWeight_limit hr (mem_Icc.mp hj).1) t ht
  filter_upwards [hlow] with n h
  intro n₀ hk hkn
  by_cases h' : n₀ ≤ b
  · exact (h n₀ (mem_Icc.mpr ⟨hk,h'⟩)).le.trans (le_mul_of_one_le_right ht.le (one_le_pow₀ hR.le))
  · have hp := zero_lt_one.trans hR
    have h₁ : (n₀:ℝ)^3 ≤ t * R^n₀ :=
      (div_le_iff₀ (by positivity)).mp (hb n₀ (by omega)).le
    have h₂ := finiteVirialWeight_bound hr hk hkn
    have h₃ := virialWeight_bound hr hk
    have h₄ := virialWeight_pos hr hk
    have h₅ : 0 ≤ finiteVirialWeight n r n₀ := div_nonneg (Nat.cast_nonneg _)
      (coeff_margin_pos (by omega : 2 ≤ r) hk hkn (Or.inr rfl)).le
    exact abs_le.mpr ⟨by linarith,by linarith⟩

def virialPrefix (r m : ℕ) (z : ℕ → ℝ) : ℝ :=
  orderMax m (fun i => virialWeight r i * |cycleTarget r z i|)

theorem virialPrefix_bound (hr : 3 ≤ r) {p : Pairing n r} (hp : SimplePair p)
    (h₂ : 2 ≤ m) (hm : m ≤ n) (hR : 1 < R) (ht : 0 < t)
    (hun : ∀ i, 2 ≤ i → i ≤ n → |finiteVirialWeight n r i - virialWeight r i| ≤ t * R^i)
    (htail : ∀ i : ℕ, m < i → (i:ℝ)^3 ≤ t * R^i) :
    |fullVirial p - virialPrefix r m (circuitCount p)| ≤
      t * wt n R (sampleLog p) + (m:ℝ)^3 * inventoryDistance m p := by
  let f := sampleLog p
  let g := fun i => virialWeight r i * |cycleTarget r (circuitCount p) i|
  have h₀ : 2 ≤ r := by omega
  have hR' : 0 < R := zero_lt_one.trans hR
  have hw (i : ℕ) (hi : i ≤ n) : t * R^i * |coeff n f i| ≤ t * wt n R f := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => R^j * |coeff n f j|)
      (fun _ _ => by positivity) (mem_range_succ_iff.mpr hi)) ht.le
  have hx (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ m) :
      |scaledVirial n r f i - g i| ≤ t * wt n R f + (m:ℝ)^3 * inventoryDistance m p := by
    let A := coeff n f i
    let B := cycleTarget r (circuitCount p) i
    have hg : scaledVirial n r f i = finiteVirialWeight n r i * |A| := by
      unfold scaledVirial orderError finiteVirialWeight A
      ring
    rw [hg]
    refine (abs_sub_le _ (virialWeight r i * |A|) _).trans (add_le_add ?_ ?_)
    · rw [← sub_mul,abs_mul,abs_abs]
      exact (mul_le_mul_of_nonneg_right (hun i hi (hi'.trans hm)) (abs_nonneg _)).trans
        (hw i (hi'.trans hm))
    · change |virialWeight r i * |A| - virialWeight r i * |B| | ≤ _
      rw [← mul_sub,abs_mul,abs_of_pos (virialWeight_pos hr hi)]
      have h₁ : virialWeight r i ≤ (m:ℝ)^3 := (virialWeight_bound hr hi).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hi') _)
      have h₂' : |A-B| ≤ inventoryDistance m p := abs_le_truncMass hi'
        (fun j => coeff n f j - cycleTarget r (circuitCount p) j)
      exact mul_le_mul h₁ ((abs_abs_sub_abs_le _ _).trans h₂') (abs_nonneg _) (by positivity)
  obtain ⟨j,hj,hjn,ha,h⟩ := orderMax_attained (h₂.trans hm) (orderError n f (uRef n r))
  obtain ⟨k,hk,hkm,hb,h'⟩ := orderMax_attained h₂ g
  have hf : fullVirial p = scaledVirial n r f j := by
    have hy := matching_maxima (h₂.trans hm) h₀
      (matchingCount_pos (by omega) (simplePair_iff_regular.mp hp))
    rw [fullVirial,hy.2]
    exact congrArg (fun x => (n:ℝ)*x) ha
  have hg : virialPrefix r m (circuitCount p) = g k := hb
  rw [hf,hg,abs_le]
  constructor
  · have hi : scaledVirial n r f k ≤ scaledVirial n r f j :=
      mul_le_mul_of_nonneg_left (h k hk (hkm.trans hm)) (Nat.cast_nonneg n)
    change -(t * wt n R f + _) ≤ _
    linarith only [hi,(abs_le.mp (hx k hk hkm)).1]
  · change _ ≤ t * wt n R f + _
    by_cases hj' : j ≤ m
    · linarith only [h' j hj hj',(abs_le.mp (hx j hj hj')).2]
    · have hgj : 0 ≤ g k := mul_nonneg (virialWeight_pos hr hk).le (abs_nonneg _)
      have ht' : scaledVirial n r f j ≤ t * wt n R f :=
        (scaledVirial_bound h₀ hj hjn f).trans
          ((mul_le_mul_of_nonneg_right (htail j (by omega)) (abs_nonneg _)).trans (hw j hjn))
      exact (sub_le_self _ hgj).trans (ht'.trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (truncMass_nonneg _ _))))

/-- For the observed cycles, the exact weights from the limiting random
variable already approximate the full scaled maximum in probability. -/
theorem virial_prefix_approximation (hr : 3 ≤ r) (hc : 0 < c)
    (hu : c < 1 / Real.log ((r:ℝ)-1)) {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 1-δ < simpleProb n r (fun p =>
      |fullVirial p - virialPrefix r (logCut c n) (circuitCount p)| < ε) := by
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
  filter_upwards [eventually_ge_atTop r,hK,hg,(logCut_grows hc).eventually
    (eventually_ge_atTop (max 2 b)),hs.eventually (gt_mem_nhds (by positivity : 0 < ε/2)),
    smallCut_eventually r hc,virialWeight_uniform hr hS hu'] with n hn h₁ h₂ hm hx hs' hw
  let m := logCut c n
  have hmn : m ≤ n := by have h := hs'.half; unfold m; omega
  have hm' : 2 ≤ m ∧ b ≤ m := max_le_iff.mp hm
  let P := fun p : Pairing n r => inventoryDistance m p ≤ K * prefixRate n m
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
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ (m:ℝ)^3)) ?_
      change (m:ℝ)^3 * (K * prefixRate n m) < ε/2
      rw [show (m:ℝ)^3 * (K * prefixRate n m) = K * ((m:ℝ)^7/n) by unfold prefixRate; ring]
      exact hx
    linarith only [ha,hz])
  have h₂' : 1-δ/2 < simpleProb n r (fun p => Q (pairGraph p)) := by
    rw [simpleProb,pairing_conditional hn Q]
    exact h₂
  change 1-δ/2 < simpleProb n r P at h₁
  change 1-δ < simpleProb n r T
  linarith only [h₁,h₂',hh]

end Virial.RandomMatching

namespace Virial.RandomMatching

theorem virialPrefix_eventually_eq {r : ℕ} (hr : 3 ≤ r) {v : ℕ → ℕ}
    (ht : Tendsto (virialTerm r v) atTop (𝓝 0)) :
    ∀ᶠ m : ℕ in atTop, virialPrefix r m (fun i => v i) = virialSup r v := by
  obtain ⟨j,hj,he,h⟩ := virialSup_attained hr ht
  filter_upwards [eventually_ge_atTop j] with m hm
  obtain ⟨k,hk,_,hk',h'⟩ := orderMax_attained (hj.trans hm) (virialTerm r v)
  change orderMax m (virialTerm r v) = _
  rw [hk',he]
  exact le_antisymm (h k hk) (h' j hj hm)

end Virial.RandomMatching
