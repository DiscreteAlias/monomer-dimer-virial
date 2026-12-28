import Virial.RandomCircuitPatterns
import Virial.RandomScalarPatterns
import Virial.RandomCircuitCross

/-!
# Mean discrepancy of forced circuit counts

After forcing a circuit and deleting it once, every old circuit disjoint
in inputs and outputs remains. Bound the negative part by the cost of the
two intersections and recover the signed first moment by size bias.
This avoids a uniform conditional bound over prescriptions.
-/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Stein
open Forcing Inventory
variable {n r m : ℕ}

def forcedLoss (n r i k : ℕ) : ℝ :=
  2 * (loss n r i k * occMean n r k)

def crossError (n r i k : ℕ) : ℝ :=
  pairAvg (fun p : Pairing n r => circuitCount p i * circuitCount p k) -
    (if i = k then cMean n r i else 0) - cMean n r i * cMean n r k +
    2 * cMean n r i * forcedLoss n r i k

private theorem forced_positive {p : Pairing n r} {s : EdgeSet n r}
    {i : ℕ} (hs : s ∈ circuits p i) (q : Pairing n r) :
    0 < (circuits (force (word p s) q) i).card :=
  card_pos.mpr ⟨s,forced_circuit hs q⟩

theorem moved_value (i j : Fin (m+1)) {w : Prescription n r}
    (hw : w ∈ circuitPatterns n r m i) (q : Pairing n r) :
    (moved (circuitPatterns n r m) i w q j : ℝ) =
      circuitCount (force w q) j.val - (if i.val = j.val then 1 else 0) := by
  obtain ⟨p,s,hs,rfl⟩ := mem_circuitPatterns.mp hw
  rw [moved,circuitPatterns_counts]
  by_cases h : j = i
  · subst j
    simp only [death,putAt,if_true,observed,circuitCount,
      Nat.cast_sub (show 1 ≤ _ from forced_positive hs q),Nat.cast_one]
  · have h' : i.val ≠ j.val := fun he => h (Fin.ext he.symm)
    simp [death,putAt,h,h',observed,circuitCount]

private theorem survivors_le (i j : Fin (m+1)) {p : Pairing n r} {s : EdgeSet n r}
    (hs : s ∈ circuits p i.val) (q : Pairing n r) :
    (∑ t ∈ circuits q j.val,
      mark (Disjoint s t) * mark (Disjoint (s.image p) (t.image q))) ≤
      (moved (circuitPatterns n r m) i (word p s) q j : ℝ) := by
  let D := (circuits q j.val).filter fun t =>
    Disjoint s t ∧ Disjoint (s.image p) (t.image q)
  let E := circuits (force (word p s) q) j.val
  have he : (∑ t ∈ circuits q j.val,
      mark (Disjoint s t) * mark (Disjoint (s.image p) (t.image q))) = (D.card:ℝ) := by
    calc
      _ = ∑ _t ∈ D, (1:ℝ) := by
        unfold D
        rw [sum_filter]
        refine sum_congr rfl fun t _ => ?_
        by_cases h₁ : Disjoint s t <;> by_cases h₂ : Disjoint (s.image p) (t.image q) <;>
          simp [h₁,h₂]
      _ = _ := by simp
  have hsub : D ⊆ E.erase s := by
    intro t ht
    obtain ⟨h₀,h₁,h₂⟩ := mem_filter.mp ht
    refine mem_erase.mpr ⟨?_,forced_survives h₀ h₁ h₂⟩
    intro h
    obtain ⟨x,hx⟩ := (mem_circuits.mp hs).2.2.1
    exact disjoint_left.mp h₁ hx (by rw [h]; exact hx)
  rw [he,moved,circuitPatterns_counts]
  apply Nat.cast_le.mpr
  by_cases h : j = i
  · subst j
    have hc := card_le_card hsub
    rw [card_erase_of_mem (show s ∈ E from forced_circuit hs q)] at hc
    simpa only [death,putAt,if_true,observed,E] using hc
  · have hc := card_le_card (hsub.trans (erase_subset _ _))
    simpa only [death,putAt,if_neg h,observed,E] using hc

theorem forced_discrepancy (hn : 0 < n) (hr : 0 < r) (i j : Fin (m+1))
    {w : Prescription n r} (hw : w ∈ circuitPatterns n r m i) :
    pairAvg (fun p => |(counts (circuitPatterns n r m) p j : ℝ) -
      moved (circuitPatterns n r m) i w p j|) ≤
      pairAvg (fun q => circuitCount (force w q) j.val) -
        (if i.val = j.val then 1 else 0) - cMean n r j.val +
        2 * forcedLoss n r i.val j.val := by
  obtain ⟨p,s,hs,rfl⟩ := mem_circuitPatterns.mp hw
  let Y := fun q => ∑ t ∈ circuits q j.val,
    mark (Disjoint s t) * mark (Disjoint (s.image p) (t.image q))
  have hy : cMean n r j.val - forcedLoss n r i.val j.val ≤ pairAvg Y := by
    have h := avoid_two hn hr s p (fun q => circuits_sub q j.val)
    rw [(mem_circuits.mp hs).1] at h
    exact h
  have hw' : word p s ∈ circuitPatterns n r m i :=
    mem_circuitPatterns.mpr ⟨p,s,hs,rfl⟩
  calc
    _ ≤ pairAvg (fun q => circuitCount q j.val +
        (circuitCount (force (word p s) q) j.val - (if i.val = j.val then 1 else 0)) -
        2 * Y q) := by
      refine pairAvg_mono fun q => ?_
      have hl : Y q ≤ circuitCount q j.val := by
        unfold Y circuitCount
        simpa only [sum_const,nsmul_eq_mul,mul_one] using
          (sum_le_sum (s := circuits q j.val) (f := fun t =>
            mark (Disjoint s t) * mark (Disjoint (s.image p) (t.image q)))
            (g := fun _ => (1:ℝ)) fun _ _ =>
              mul_le_one₀ (mark_le_one _) (mark_nonneg _) (mark_le_one _))
      have hu := survivors_le i j hs q
      rw [moved_value i j hw' q] at hu
      change Y q ≤ _ at hu
      rw [moved_value i j hw' q,circuitPatterns_counts]
      change |circuitCount q j.val - _| ≤ _
      apply abs_le.mpr
      constructor <;> linarith only [hl,hu]
    _ ≤ _ := by
      rw [pairAvg_sub,pairAvg_add,pairAvg_sub,pairAvg_const,pairAvg_mul]
      unfold cMean at hy ⊢
      linarith only [hy]

def meanChange (n r : ℕ) (i j : Fin (m+1)) : ℝ :=
  let G := circuitPatterns n r m
  ∑ w ∈ G i, pairingFraction n r (Fits w) *
    pairAvg (fun p => |(counts G p j:ℝ) - moved G i w p j|)

theorem meanChange_bound (hn : 0 < n) (hr : 0 < r) (i j : Fin (m+1)) :
    meanChange n r i j ≤ crossError n r i.val j.val := by
  let G := circuitPatterns n r m
  let a := fun w => pairingFraction n r (Fits w)
  let u := fun w : Prescription n r => pairAvg (fun q : Pairing n r => circuitCount (force w q) j.val)
  let b := (if i.val = j.val then (1:ℝ) else 0) + cMean n r j.val -
    2 * forcedLoss n r i.val j.val
  have ha : ∑ w ∈ G i, a w = cMean n r i.val := circuitPatterns_mean n r i
  have hu : ∑ w ∈ G i, a w * u w =
      pairAvg (fun p : Pairing n r => circuitCount p i.val * circuitCount p j.val) :=
    (circuit_size_bias i (fun p => circuitCount p j.val)).symm
  calc
    _ ≤ ∑ w ∈ G i, a w * (u w - b) := by
      refine sum_le_sum fun w hw => mul_le_mul_of_nonneg_left ?_ ?_
      · refine (forced_discrepancy hn hr i j hw).trans_eq ?_
        unfold u b
        ring
      · unfold a pairingFraction
        exact div_nonneg (Nat.cast_nonneg _) (pairCard_pos n r).le
    _ = _ := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib,← sum_mul,ha,hu]
      unfold b crossError
      split <;> ring

theorem averaged_circuit_bound (hn : 0 < n) (hr : 0 < r) (i : Fin (m+1)) :
    Scalar.averaged (circuitPatterns n r m) i ≤
      ∑ j : Fin (m+1), crossError n r i.val j.val := by
  unfold Scalar.averaged
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun j _ => meanChange_bound hn hr i j

theorem crossError_limit (hr : 3 ≤ r) (i k : ℕ) :
    Tendsto (fun n => crossError n r i k) atTop (𝓝 0) := by
  have hu : Tendsto (fun n => occMean n r k) atTop (𝓝 (occSeries r k)) :=
    occSeries_limit hr k
  have hv : Tendsto (fun n => forcedLoss n r i k) atTop (𝓝 0) := by
    simpa only [forcedLoss,zero_mul,mul_zero] using
      (((loss_limit (by omega : 0 < r) i k).mul hu).const_mul 2)
  have hd : Tendsto (fun n => if i = k then cMean n r i else 0) atTop
      (𝓝 (if i = k then center r i else 0)) := by
    by_cases h : i = k
    · simpa only [if_pos h] using cMean_limit hr i
    · simp only [if_neg h]; exact tendsto_const_nhds
  have hi := cMean_limit hr i
  have h := (((circuit_cross_limit hr i k).sub hd).sub (hi.mul (cMean_limit hr k))).add
    ((hi.const_mul 2).mul hv)
  simpa only [crossError,add_sub_cancel_left,sub_self,mul_zero,add_zero] using h

theorem averaged_circuit_limit (hr : 3 ≤ r) (i : Fin (m+1)) :
    Tendsto (fun n => Scalar.averaged (circuitPatterns n r m) i) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => ∑ j : Fin (m+1), crossError n r i.val j.val)
      atTop (𝓝 0) := by
    simpa only [sum_const_zero] using
      (tendsto_finset_sum univ (fun j _ => crossError_limit hr i.val (Fin.val (j : Fin (m+1)))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => Scalar.averaged_nonneg _ _) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact averaged_circuit_bound hn (by omega) i

end Virial.RandomMatching.Stein
