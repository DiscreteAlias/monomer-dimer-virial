import Virial.RandomSingleRecovery

/-!
# Perturbing a single coefficient

Only a prefix of length at most k/2 is needed. Thus a reverse ratio
through that prefix suffices and no factorial estimate is required.
-/
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse
open Estimation

variable {n r k i j m : ℕ} {S x : ℝ}

/-- Uniform bound on the amplification of a relative reporting error. -/
theorem reverse_step (hr : 3 ≤ r) (hk : k ≤ n) (hg : 0 < gap n r k)
    (hi : 2*(i+1) ≤ k) :
    (k:ℝ) * ordered n r k i ≤ 16*r*(n:ℝ) * ordered n r k (i+1) := by
  let t := k-(i+1)
  have ht : k-i = t+1 := by unfold t; omega
  have ht' : (t:ℝ) ≤ n := by exact_mod_cast (by unfold t; omega : t ≤ n)
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hk' : (k:ℝ) ≤ 2*((t:ℝ)+1) := by
    exact_mod_cast (by unfold t; omega : k ≤ 2*(t+1))
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨hp,_,hu⟩ := weight_step hr hk hg t
  have hw := (weight_step hr hk hg (t+1)).1
  have he : 2 * (((r:ℝ)-1)*(2*(n-k:ℝ)+1+2*t+1) +
      (2*(n-k:ℝ)+1+((r:ℝ)-2)*n+t)) ≤ 16*r*(n:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left ht' (show 0 ≤ (r:ℝ) by positivity),
      mul_le_mul_of_nonneg_left hn (show 0 ≤ (r:ℝ) by positivity),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (Nat.cast_nonneg (α := ℝ) k),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (Nat.cast_nonneg (α := ℝ) n)]
  unfold ordered
  rw [ht]
  exact (mul_le_mul_of_nonneg_right hk' hw.le).trans (by
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right he hp.le)

theorem reverse_prefix (hr : 3 ≤ r) (hk : k ≤ n) (hg : 0 < gap n r k)
    (hn : 0 < n) (hi : 2*i ≤ k) (hs : 16*r*((k:ℝ)/n) ≤ 1) :
    ((k:ℝ)/n)^(2*i) * ordered n r k 0 ≤ ordered n r k i := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  induction i with
  | zero => simp
  | succ i ih =>
    have hu : ((k:ℝ)/n) * ordered n r k i ≤ 16*r * ordered n r k (i+1) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hn', mul_right_comm]
      exact reverse_step hr hk hg hi
    rw [show 2*(i+1) = 2+2*i by omega, pow_add, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ih (by omega)) (sq_nonneg _)).trans ?_
    rw [sq, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
    rw [← mul_assoc, mul_comm _ (16*(r:ℝ))]
    exact mul_le_of_le_one_left ((ordered_falls hr hk hg).pos (i+1) (by omega)).le hs

/-- A common reference for every graph of the same public design. -/
theorem observation_tail {p : Pairing n r} (hr : 3 ≤ r) (hk : k ≤ n)
    (hp : SimplePair p) (hg : 0 < gap n r k) (hS : 1 ≤ S)
    (hs : S*scale n r k ≤ 1) (T : ℕ)
    (hz : ∀ i, 0 < i → i ≤ T → loopCoeff p i = 0) :
    |observation p k / ordered n r k 0 - 1| ≤
      Inverse.mass (loopCoeff p) k S * (S*scale n r k)^(T+1) := by
  have hf : Falling (ordered n r k) k (scale n r k) := ordered_falls hr hk hg
  have hb := hf.pos 0 (Nat.zero_le k)
  have hpos : 0 < S := by linarith
  have hx : 0 ≤ scale n r k := by unfold scale; positivity
  have he : observation p k / ordered n r k 0 - 1 =
      (observation p k - ordered n r k 0) / ordered n r k 0 := by
    rw [sub_div, div_self hb.ne']
  rw [he, abs_div, abs_of_pos hb, div_le_iff₀ hb]
  have ht : observation p k - ordered n r k 0 =
      ∑ i ∈ Ico 1 (k+1), loopCoeff p i * ordered n r k i := by
    unfold observation
    rw [← stubCount_nat_of_simple hp, extract_count hr hk]
    change (∑ i ∈ range (k+1), loopCoeff p i * ordered n r k i) - _ = _
    rw [← sum_range_add_sum_Ico _ (show 1 ≤ k+1 by omega)]
    simp
  rw [ht]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [Inverse.mass, sum_mul, sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    ((fun i hi => mem_range.mpr (mem_Ico.mp hi).2) : Ico 1 (k+1) ⊆ range (k+1)) ?_)
  · apply sum_le_sum
    intro i hi
    obtain ⟨hil,hir⟩ := mem_Ico.mp hi
    have hik : i ≤ k := by omega
    by_cases hu : i ≤ T
    · rw [hz i hil hu, zero_mul, abs_zero, zero_div, zero_mul, zero_mul]
    rw [abs_mul, abs_of_pos (hf.pos i hik)]
    have hu' := hf.ratio hx (Nat.zero_le i) hik
    rw [Nat.sub_zero] at hu'
    refine (mul_le_mul_of_nonneg_left hu' (abs_nonneg _)).trans ?_
    have ha := pow_le_pow_of_le_one (mul_nonneg hpos.le hx) hs (show T+1 ≤ i by omega)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ |loopCoeff p i|/S^i)) hb.le)
    rw [mul_pow]
    exact le_of_eq (by field_simp <;> ring)
  · intros
    positivity


theorem no_cycles_loop {p : Pairing n r} {T : ℕ} (hp : Clean p T)
    (hz : ∀ i, i ≤ T → circuitCount p i = 0) (j : ℕ) (hj : 0 < j) (ht : j ≤ T) :
    loopCoeff p j = 0 := by
  have he (i : ℕ) (hi : i ≤ T) : logAt (PowerSeries.mk (loopCoeff p)) i = 0 := by
    have hc : Clean p i := fun d h => hp d (h.trans hi)
    rw [hc.logAt_loop, cycleLog, hz i hi, sub_self, zero_add]
    apply sum_eq_zero
    intro d hd
    have := mem_range.mp hd
    rw [hz d (by omega), mul_zero]
  apply mul_left_cancel₀ (show (j:ℝ) ≠ 0 by positivity)
  rw [logAt_pointed (loopCoeff_zero p), mul_zero]
  apply sum_eq_zero
  intro i hi
  have := mem_range.mp hi
  rw [he (i+1) (by omega), zero_mul, mul_zero]

def Quiet (p : Pairing n r) (k T : ℕ) (S C : ℝ) :=
  SimplePair p ∧ Clean p T ∧ (∀ i, i ≤ T → circuitCount p i = 0) ∧
  Inverse.mass (loopCoeff p) k S ≤ C

theorem quiet_bound {p : Pairing n r} {T : ℕ} {C : ℝ} (hr : 3 ≤ r) (hk : k ≤ n)
    (hg : 0 < gap n r k) (hS : 1 ≤ S) (hs : S*scale n r k ≤ 1) (hC : 0 ≤ C)
    (hx : scale n r k ≤ (k:ℝ)/n) (hp : Quiet p k T S C) :
    |observation p k / ordered n r k 0 - 1| ≤ C * S^(T+1) * ((k:ℝ)/n)^(T+1) := by
  have hpos : 0 < S := by linarith
  refine (observation_tail hr hk hp.1 hg hS hs T
    (no_cycles_loop hp.2.1 hp.2.2.1)).trans ?_
  rw [mul_assoc, ← mul_pow]
  have hu : 0 ≤ scale n r k := by unfold scale; positivity
  exact mul_le_mul hp.2.2.2 (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hx hpos.le) _) (by positivity) hC

end Virial.RandomMatching.Inverse
