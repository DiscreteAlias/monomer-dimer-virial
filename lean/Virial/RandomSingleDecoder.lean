import Virial.RandomSingleWeights
import Virial.RandomPointLogClean
import Virial.RandomSimpleCycles

/-! Quantitative recovery with signed tails and a perturbed observation. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse

def digit (b : ℕ → ℝ) (z : ℝ) (j : ℕ) : ℝ :=
  (round ((z - ∑ i ∈ range j,
    if _h : i < j then digit b z i * b i else 0) / b j) : ℤ)
termination_by j
decreasing_by omega

theorem digit_eq (b : ℕ → ℝ) (z : ℝ) (j : ℕ) :
    digit b z j = (round ((z - ∑ i ∈ range j, digit b z i * b i) / b j) : ℤ) := by
  rw [digit]
  have e : (∑ i ∈ range j, if i < j then digit b z i * b i else 0) =
      ∑ i ∈ range j, digit b z i * b i :=
    sum_congr rfl fun i hi => if_pos (mem_range.mp hi)
  simp only [dite_eq_ite, e]

def mass (y : ℕ → ℝ) (k : ℕ) (S : ℝ) := ∑ i ∈ range (k+1), |y i| / S^i

variable {b y : ℕ → ℝ} {j J k : ℕ} {x S z : ℝ}

structure Falling (b : ℕ → ℝ) (k : ℕ) (x : ℝ) : Prop where
  pos : ∀ i, i ≤ k → 0 < b i
  step : ∀ i, i < k → b (i+1) ≤ b i * x

theorem Falling.ratio (hf : Falling b k x) (hx : 0 ≤ x)
    {i : ℕ} (hji : j ≤ i) (hik : i ≤ k) : b i ≤ b j * x^(i-j) := by
  induction i, hji using Nat.le_induction with
  | base => simp
  | succ i h ih =>
    rw [Nat.succ_sub h, pow_succ, ← mul_assoc]
    exact (hf.step i hik).trans (mul_le_mul_of_nonneg_right (ih (by omega)) hx)

theorem tail_bound (hf : Falling b k x) (hx : 0 ≤ x) (hS : 1 ≤ S) (hs : S*x ≤ 1)
    (y : ℕ → ℝ) (hj : j ≤ J) (hJ : J ≤ k) :
    |∑ i ∈ Ico (j+1) (k+1), y i * b i| ≤
      mass y k S * (S^J * (S*x)) * b j := by
  have hpos : 0 < S := by linarith
  have hb := hf.pos j (hj.trans hJ)
  have ht : 0 ≤ S*x := by positivity
  calc
    _ ≤ ∑ i ∈ Ico (j+1) (k+1), |y i * b i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Ico (j+1) (k+1), |y i| / S^i * (S^J * (S*x)) * b j := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hil,hir⟩ := mem_Ico.mp hi
      have hik : i ≤ k := by omega
      have hxi : (S*x)^(i-j) ≤ S*x := by
        simpa using pow_le_pow_of_le_one ht hs (show 1 ≤ i-j by omega)
      rw [abs_mul, abs_of_pos (hf.pos i hik)]
      calc
        _ ≤ |y i| * (b j * x^(i-j)) :=
          mul_le_mul_of_nonneg_left (hf.ratio hx (by omega : j ≤ i) hik) (abs_nonneg _)
        _ = |y i| / S^i * (S^j * (S*x)^(i-j)) * b j := by
          rw [mul_pow, ← mul_assoc (S^j), ← pow_add, Nat.add_sub_of_le (by omega : j ≤ i)]
          field_simp
        _ ≤ _ := by
          have hp := mul_le_mul (pow_le_pow_right₀ hS hj) hxi (pow_nonneg ht _) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) hb.le
    _ ≤ ∑ i ∈ range (k+1), |y i| / S^i * (S^J * (S*x)) * b j := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun i hi => mem_range.mpr (mem_Ico.mp hi).2
      · intros
        positivity
    _ = _ := by rw [mass, sum_mul, sum_mul]

theorem digit_correct (hf : Falling b k x) (hx : 0 ≤ x) (hS : 1 ≤ S) (hs : S*x ≤ 1)
    (hJ : J ≤ k) (hy : ∀ i, i ≤ J → ∃ t : ℤ, y i = (t:ℝ))
    (he : |z - ∑ i ∈ range (k+1), y i * b i| <
      (1/2 - mass y k S * (S^J * (S*x))) * b J)
    (j : ℕ) (hj : j ≤ J) : digit b z j = y j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hbj := hf.pos j (hj.trans hJ)
    have ht : 0 < 1/2-mass y k S * (S^J * (S*x)) :=
      pos_of_mul_pos_left ((abs_nonneg _).trans_lt he) (hf.pos J hJ).le
    have hx1 : x ≤ 1 := (le_mul_of_one_le_left hx hS).trans hs
    have hm : b J ≤ b j := (hf.ratio hx hj hJ).trans
      (mul_le_of_le_one_right hbj.le (pow_le_one₀ hx hx1))
    have hu := he.trans_le (mul_le_mul_of_nonneg_left hm ht.le)
    have heq : (∑ i ∈ range j, digit b z i * b i) = ∑ i ∈ range j, y i * b i := by
      refine sum_congr rfl fun i hi => ?_
      have his := mem_range.mp hi
      rw [ih i his (by omega)]
    rw [digit_eq, heq]
    obtain ⟨t,hyt⟩ := hy j hj
    have hpart : (∑ i ∈ range (k+1), y i * b i) =
        (∑ i ∈ range j, y i * b i) + y j * b j + ∑ i ∈ Ico (j+1) (k+1), y i * b i := by
      rw [← sum_range_succ, sum_range_add_sum_Ico _ (by omega)]
    rw [hpart, hyt] at hu
    have hv := tail_bound hf hx hS hs y hj hJ
    rw [hyt]
    apply congrArg (fun m : ℤ => (m : ℝ))
    apply round_eq_iff.mpr
    rw [Set.mem_Ico, le_div_iff₀ hbj, div_lt_iff₀ hbj]
    rw [abs_lt] at hu
    rw [abs_le] at hv
    constructor <;> linarith

def recoverCycles (b : ℕ → ℝ) (z : ℝ) (d : ℕ) : ℝ :=
  if d = 0 then 0 else logAt (PowerSeries.mk (digit b z)) d -
    ∑ i ∈ range (d/2+1), if _h : i < d then
      cycleSign d i * recoverCycles b z i else 0
termination_by d
decreasing_by omega

theorem logAgree {f g : ℕ → ℝ} (hg : g 0 = 1)
    (he : ∀ i, i ≤ j → f i = g i) :
    logAt (PowerSeries.mk f) j = logAt (PowerSeries.mk g) j := by
  refine logAt_of_pointed_through ((he 0 (by omega)).trans hg) (by simp [logAt]) ?_
  intro k hk
  rw [he k hk, logAt_pointed hg k]
  exact sum_congr rfl fun i _ => by rw [he (k-(i+1)) (by omega)]

theorem cycles_correct {n r : ℕ} {p : Pairing n r} (hc : Clean p J)
    (hd : ∀ i, i ≤ J → digit b z i = loopCoeff p i) (d : ℕ) (hj : d ≤ J) :
    recoverCycles b z d = circuitCount p d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rw [recoverCycles]
    by_cases he : d = 0
    · rw [if_pos he, he]
      have hz : circuits p 0 = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun s hs => ?_
        obtain ⟨hs,ht⟩ := mem_circuits.mp hs
        exact (card_pos.mpr ht.2.1).ne' hs
      simp [circuitCount, hz]
    have hh : Clean p d := fun e h => hc e (h.trans hj)
    rw [if_neg he, logAgree (loopCoeff_zero p) (fun i hi => hd i (hi.trans hj)),
      hh.logAt_loop, cycleLog, sub_zero]
    have eq : (∑ i ∈ range (d/2+1), if i < d then
        cycleSign d i * recoverCycles b z i else 0) =
        ∑ i ∈ range (d/2+1), cycleSign d i * circuitCount p i := by
      apply sum_congr rfl
      intro i hi
      have him := mem_range.mp hi
      have hi' : i < d := by omega
      rw [if_pos hi', ih i hi' (by omega)]
    simp only [dite_eq_ite, eq, add_sub_cancel_right]

def ordered (n r k i : ℕ) : ℝ := weight n r k (k-i)

theorem ordered_falls {n r : ℕ} (hr : 3 ≤ r) (hk : k ≤ n) (hg : 0 < gap n r k) :
    Falling (ordered n r k) k (k/gap n r k) := by
  refine ⟨fun i _ => (weight_step hr hk hg (k-i)).1, ?_⟩
  intro i hi
  let t := k-(i+1)
  have hu := (weight_step hr hk hg t).2.1
  have ht : k-i = t+1 := by unfold t; omega
  have hle : (t:ℝ)+1 ≤ k := by exact_mod_cast (by omega : t+1 ≤ k)
  unfold ordered
  rw [ht, ← mul_div_assoc, le_div_iff₀ hg, mul_comm _ (gap n r k), mul_comm _ (k:ℝ)]
  exact hu.trans (mul_le_mul_of_nonneg_right hle (weight_step hr hk hg (t+1)).1.le)

theorem clean_integer {n r : ℕ} {p : Pairing n r} (hc : Clean p J) (i : ℕ) (hi : i ≤ J) :
    ∃ t : ℤ, loopCoeff p i = (t:ℝ) := by
  have ht := abs_loopCoeff_sub_le p i
  rw [hc i hi, card_empty, Nat.cast_zero, mul_zero] at ht
  exact ⟨(eligiblePairs p i).card, by
    rw [Int.cast_natCast]
    exact sub_eq_zero.mp (abs_nonpos_iff.mp ht)⟩

/-- The only graph data given to the decoder is the reported number z.
The other inputs n, r and k are public. -/
theorem decode_matching {n r : ℕ} {p : Pairing n r} (hr : 3 ≤ r)
    (hk : k ≤ n) (hp : SimplePair p) (hc : Clean p J) (hJ : J ≤ k)
    (hg : 0 < gap n r k) (hS : 1 ≤ S) (hs : S*(k/gap n r k) ≤ 1)
    (he : |z - ((matchingSets (pairGraph p) k).card:ℝ)| <
      (1/2 - mass (loopCoeff p) k S * (S^J * (S*(k/gap n r k)))) * ordered n r k J)
    (d : ℕ) (hd : d ≤ J) :
    recoverCycles (ordered n r k) z d =
      ((Inventory.graphCycles (pairGraph p) d).card : ℝ) := by
  rw [← stubCount_nat_of_simple hp, extract_count hr hk] at he
  rw [Inventory.graphCycles_card hp]
  exact cycles_correct hc
    (digit_correct (ordered_falls hr hk hg) (by positivity) hS hs hJ (clean_integer hc) he)
    d hd

end Virial.RandomMatching.Inverse
