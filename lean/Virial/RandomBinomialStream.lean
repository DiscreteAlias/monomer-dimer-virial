import Virial.RandomBinomialTail
import Virial.RandomStreamMaximum

/-!
# Simultaneous absolute convergence on the open critical disk

A uniform first-moment estimate on the finite inventories makes the
increasing weighted absolute partial sums almost surely bounded. We
first work at one radius and then use a countable sequence cofinal in
the interval below the critical radius. The resulting probability-one
event is independent of the chosen subcritical radius.
-/

noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Classical
namespace Virial.RandomMatching.Profile
open Inventory

variable {r : ℕ} {S : ℝ}

def streamSum (r : ℕ) (S : ℝ) (m : ℕ) (z : ℕ → ℕ) : ℝ :=
  ∑ k ∈ range (m+1), S^k * |cycleTarget r (fun j => z j) k|

theorem streamSum_eq (r : ℕ) (S : ℝ) (m : ℕ) (z : ℕ → ℕ) :
    streamSum r S m z = subcriticalTail r S 0 (streamPrefix m z) := by
  simp only [streamSum,subcriticalTail,Nat.sub_zero,zero_add]
  refine sum_congr rfl fun k hk => ?_
  have he : cycleTarget r (fun j => z j) k =
      cycleTarget r (Inventory.extend (streamPrefix m z)) k := by
    apply cycleTarget_congr
    intro j hj
    rw [Inventory.extend,dif_pos (hj.trans (mem_range_succ_iff.mp hk)),streamPrefix]
  rw [he]

theorem streamSum_measurable (r : ℕ) (S : ℝ) (m : ℕ) : Measurable (streamSum r S m) := by
  have h := measurable_of_countable (subcriticalTail (m := m) r S 0)
  rw [show streamSum r S m = (subcriticalTail (m := m) r S 0) ∘ streamPrefix m from
    funext (streamSum_eq r S m)]
  exact h.comp (measurable_streamPrefix m)

theorem streamSum_mono (r : ℕ) (hS : 0 ≤ S) (z : ℕ → ℕ) :
    Monotone (fun m => streamSum r S m z) := by
  intro m n h
  exact sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.succ_le_succ h)) (fun k _ _ => by positivity)

theorem streamSum_bound (hr : 3 ≤ r) (hS : 0 ≤ S) (hu : S < criticalRadius r)
    {x : ℝ} (hx : 0 < x) (m : ℕ) :
    (stream hr).real {z | x ≤ streamSum r S m z} ≤
      ((r:ℝ)+2) * (1 - S / criticalRadius r)⁻¹ / x := by
  have he : {z | x ≤ streamSum r S m z} =
      {z | x ≤ subcriticalTail r S 0 (streamPrefix m z)} := by
    ext z
    rw [Set.mem_setOf_eq,Set.mem_setOf_eq,streamSum_eq]
  rw [he,stream_event hr m (fun v => x ≤ subcriticalTail r S 0 v)]
  simpa only [pow_zero,mul_one] using tail_probability_le hr hS hu hx 0 m

theorem streamSum_bounded (hr : 3 ≤ r) (hS : 0 ≤ S) (hu : S < criticalRadius r) :
    ∀ᵐ z ∂stream hr, ∃ b : ℕ, ∀ m : ℕ, streamSum r S m z < b := by
  letI := stream_probability hr
  let E := fun b m : ℕ => {z | streamSum r S m z < b}
  let B := ⋃ b, ⋂ m, E b m
  have he (b m : ℕ) : MeasurableSet (E b m) :=
    measurableSet_lt (streamSum_measurable r S m) measurable_const
  have hm (b : ℕ) : Antitone (E b) := by
    intro i j hij z hz
    exact (streamSum_mono r hS z hij).trans_lt hz
  have hb : (stream hr).real B = 1 := by
    refine le_antisymm ((measureReal_mono (Set.subset_univ B)).trans_eq probReal_univ) ?_
    apply le_of_forall_pos_le_add
    intro δ hd
    let C := ((r:ℝ)+2) * (1 - S / criticalRadius r)⁻¹
    have ht : Tendsto (fun b : ℕ => C / (b:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    obtain ⟨b,hb,hδ⟩ := ((eventually_ge_atTop 1).and (ht.eventually (gt_mem_nhds hd))).exists
    have hp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have h (m : ℕ) : 1-δ ≤ (stream hr).real (E b m) := by
      have hc : (E b m)ᶜ = {z | (b:ℝ) ≤ streamSum r S m z} := by
        ext z
        simp only [E,Set.mem_compl_iff,Set.mem_setOf_eq,not_lt]
      have hl : (stream hr).real (E b m)ᶜ ≤ δ := by
        rw [hc]
        exact (streamSum_bound hr hS hu hp m).trans (show C / (b:ℝ) < δ from hδ).le
      rw [probReal_compl_eq_one_sub (he b m)] at hl
      linarith only [hl]
    have hl := ge_of_tendsto' (stream_inter hr (E b) (he b) (hm b)) h
    have hi := measureReal_mono (μ := stream hr) (Set.subset_iUnion (fun b => ⋂ m, E b m) b)
    exact sub_le_iff_le_add.mp (hl.trans hi)
  have hB : MeasurableSet B :=
    MeasurableSet.iUnion (fun b => MeasurableSet.iInter (he b))
  have h : B ∈ ae (stream hr) := by
    rw [mem_ae_iff_prob_eq_one hB, ← ofReal_measureReal (measure_ne_top _ _), hb,
      ENNReal.ofReal_one]
  filter_upwards [h] with z hz
  simpa only [B,E,Set.mem_iUnion,Set.mem_iInter,Set.mem_setOf_eq] using hz

theorem stream_summable (hr : 3 ≤ r) (hS : 0 ≤ S) (hu : S < criticalRadius r) :
    ∀ᵐ z ∂stream hr, Summable (fun k => S^k * |cycleTarget r (fun i => z i) k|) := by
  filter_upwards [streamSum_bounded hr hS hu] with z hz
  obtain ⟨b,hb⟩ := hz
  refine summable_of_sum_le (c := (b:ℝ)) (fun k => mul_nonneg (pow_nonneg hS k)
    (abs_nonneg _)) fun T => ?_
  have ht : T ⊆ range (T.sup id+1) := fun k hk =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hk))
  exact (sum_le_sum_of_subset_of_nonneg ht (fun k _ _ => by positivity)).trans
    (hb _).le

theorem stream_summable_all (hr : 3 ≤ r) :
    ∀ᵐ z ∂stream hr, ∀ S : ℝ, 0 ≤ S → S < criticalRadius r →
      Summable (fun k => S^k * |cycleTarget r (fun i => z i) k|) := by
  let t := fun n : ℕ => criticalRadius r - 1 / ((n:ℝ)+1)
  have ht (n : ℕ) : 0 ≤ t n ∧ t n < criticalRadius r := by
    have hl : (1:ℝ) / ((n:ℝ)+1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by positivity))
    exact ⟨sub_nonneg.mpr (hl.trans (criticalRadius_bounds hr).1.le),
      sub_lt_self _ (by positivity)⟩
  have hs : ∀ᵐ z ∂stream hr, ∀ n : ℕ, Summable (fun k =>
      t n ^ k * |cycleTarget r (fun i => z i) k|) :=
    ae_all_iff.mpr fun n => stream_summable hr (ht n).1 (ht n).2
  filter_upwards [hs] with z hz
  intro S hS hu
  have hp := sub_pos.mpr hu
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / (criticalRadius r - S))
  have h : 1 / ((n:ℝ)+1) < criticalRadius r - S := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ hp).mp (hn.trans (lt_add_one _))
  have hSt : S ≤ t n := by unfold t; linarith only [h]
  exact Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg hS k) (abs_nonneg _))
    (fun k => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hS hSt k) (abs_nonneg _)) (hz n)

end Virial.RandomMatching.Profile
