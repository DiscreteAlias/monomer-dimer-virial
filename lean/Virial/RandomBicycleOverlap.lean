import Virial.RandomBicycleRepeat
import Virial.RandomBound

/-!
# Summing the leading overlap terms

The common subgraph is weighted once. After fixing the shared slots,
each completion still carries its own signed third difference. Even
a polynomial number of possible attachment markings is allowed.
-/
noncomputable section
open Finset
namespace Virial.RandomMatching.Bicycle

variable {r B A : ℝ} {e : ℕ} {ι : Type*}

def overlapSum (t h : ℕ) (S : Finset ι) (w : ι → ℝ)
    (F G : ι → Completion r B) :=
  ∑ i ∈ S, w i * ((F i).total t h * (G i).total t h)

theorem slice_bound (hr : 6 ≤ r) (hb : 1 ≤ B) {t h : ℕ}
    {S : Finset ι} {w : ι → ℝ} (F G : ι → Completion r B)
    (ha : 0 ≤ A) (hw : ∑ i ∈ S, |w i| ≤ A * (h:ℝ)^e * 8^h) :
    |overlapSum t h S w F G| ≤
      A * (cap B r t * 8)^2 * ((h:ℝ)^e * (1/4:ℝ)^h) := by
  have hr0 : 0 < r := by linarith
  have hc : 0 ≤ cap B r t := by unfold cap; positivity
  have hm : (8:ℝ)^h ≤ (1/4:ℝ)^h * (r^h)^2 := by
    rw [← pow_mul, Nat.mul_comm h 2, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by nlinarith) _
  apply le_of_mul_le_mul_right _ (show 0 < (r^h)^2 by positivity)
  unfold overlapSum
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (sq_nonneg _)).trans ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ i ∈ S, |w i| * (cap B r t * 8)^2 := by
      refine sum_le_sum fun i hi => ?_
      rw [abs_mul,abs_mul, mul_assoc, sq (r^h),mul_mul_mul_comm
        (|(F i).total t h|),sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (completion_bound hr hb (F i) t h)
          (completion_bound hr hb (G i) t h) (by positivity) (by positivity)) (abs_nonneg _)
    _ ≤ A * (h:ℝ)^e * ((1/4:ℝ)^h * (r^h)^2) * (cap B r t * 8)^2 := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (hw.trans (mul_le_mul_of_nonneg_left hm (by positivity))) (sq_nonneg _)
    _ = _ := by ring

/-- The numerical constant is independent of the order and the graph size. -/
def geometry (e : ℕ) : ℝ := ∑' h : ℕ, (h:ℝ)^e * (1/4:ℝ)^h

theorem geometry_nonneg (e : ℕ) : 0 ≤ geometry e :=
  tsum_nonneg (fun _ => by positivity)

theorem geometry_bound (e : ℕ) (H : Finset ℕ) :
    ∑ h ∈ H, (h:ℝ)^e * (1/4:ℝ)^h ≤ geometry e := by
  have hs : Summable fun h : ℕ => (h:ℝ)^e * (1/4:ℝ)^h := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one e
      (by norm_num : ‖(1/4:ℝ)‖ < 1)
  exact hs.sum_le_tsum H (fun _ _ => by positivity)

/-- The leading part of the critical overlap, with the two factors 1/N
from the excesses of the completions. No sign condition on w is needed. -/
theorem overlap_bound (hr : 6 ≤ r) (hb : 1 ≤ B) (ha : 0 ≤ A)
    (N : ℝ) (t : ℕ) (H : Finset ℕ) (S : ℕ → Finset ι) (w : ℕ → ι → ℝ)
    (F G : ℕ → ι → Completion r B)
    (hw : ∀ h ∈ H, ∑ i ∈ S h, |w h i| ≤ A * (h:ℝ)^e * 8^h) :
    |(∑ h ∈ H, overlapSum t h (S h) (w h) (F h) (G h)) / N^2| ≤
    A * (8 * 65^3 * B^2)^2 * geometry e * ((t+1:ℝ) * r^t / N)^2 := by
  rw [abs_div, abs_of_nonneg (sq_nonneg N)]
  calc
    _ ≤ (∑ h ∈ H, A * (cap B r t * 8)^2 * ((h:ℝ)^e * (1/4:ℝ)^h)) / N^2 := by
      exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
        (sum_le_sum (fun h hh => slice_bound hr hb (F h) (G h) ha (hw h hh)))) (sq_nonneg N)
    _ ≤ A * (cap B r t * 8)^2 * geometry e / N^2 := by
      rw [← mul_sum]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (geometry_bound e H) (by positivity)) (sq_nonneg N)
    _ = _ := by unfold cap; rw [div_pow]; ring

end Virial.RandomMatching.Bicycle
