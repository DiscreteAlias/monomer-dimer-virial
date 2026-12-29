import Virial.RandomBicyclePatterns
import Virial.RandomBicycleRate

/-!
# Vanishing relative variance on the degree-nine scale

All pattern counts, relative errors, and path constants in the
hypothesis must be uniform in the number of sheets. Polynomial
factors on the two sparse terms are harmless at this order.
-/
noncomputable section
open Filter Topology Finset
namespace Virial.RandomMatching.Bicycle
open Inverse.Estimation Inverse.Lift

variable {ι : Type*} {A B M : ℝ} {e k n N : ℕ}

def cost (M : ℝ) (k t : ℕ) := M * (t+1:ℝ)^k

def budgetCost (M : ℝ) (k t : ℕ) :=
  cost M k t * polyWeight t ^ 2 + 2 * cost M k t ^ 2 + 2 * cost M k t

def signal (N : ℕ) :=
  ((order N:ℝ)+1)^2 * (rate^(order N)/N)

theorem signal_pos (hn : 0 < N) : 0 < signal N := by
  have hr : 0 < rate := by linarith [rate_bounds.1]
  unfold signal
  positivity

theorem shifted_decay (j : ℕ) :
    Tendsto (fun t : ℕ => (t+1:ℝ)^j * (49/50:ℝ)^t) atTop (𝓝 0) := by
  have h := ((poly_decay j).comp (tendsto_add_atTop_nat 1)).const_mul (50/49:ℝ)
  rw [mul_zero] at h
  convert h using 1
  funext t
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,pow_succ]
  ring

theorem budget_decay (M : ℝ) (k : ℕ) :
    Tendsto (fun t : ℕ => budgetCost M k t * 516 * (49/50:ℝ)^t) atTop (𝓝 0) := by
  have h := (((shifted_decay (k+6)).const_mul (M*(65:ℝ)^6*516)).add
    ((shifted_decay (k+k)).const_mul (2*M^2*516))).add
    ((shifted_decay k).const_mul (2*M*516))
  simp only [mul_zero,add_zero] at h
  convert h using 1
  funext t
  simp only [budgetCost,polyWeight,cost,pow_add]
  ring

theorem sparse_eq (t : ℕ) (N : ℝ) :
    sparse t N = (8:ℝ)^t / N + 8^(2*t)/N^3 := by
  unfold sparse oneCost
  rw [Nat.mul_comm 2 t,pow_mul,div_pow,div_div,← pow_succ]

def upper (M : ℝ) (k : ℕ) (C : ℝ) (t : ℕ) :=
  budgetCost M k t * 516 * (49/50:ℝ)^t + C * (1/(t+1:ℝ))^2

theorem upper_decay (M : ℝ) (k : ℕ) (C : ℝ) :
    Tendsto (upper M k C) atTop (𝓝 0) := by
  have hz : Tendsto (fun t : ℕ => 1/(t+1:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [show (0:ℝ)^2 = 0 by norm_num,mul_zero,add_zero] using (budget_decay M k).add ((hz.pow 2).const_mul C)

theorem variance_nonneg (P : Law (Pairing n 9)) (t : ℕ) : 0 ≤ variance P t :=
  sum_nonneg fun p _ => mul_nonneg (P.nonneg p) (sq_nonneg _)

theorem normalized {P : Law (Pairing n 9)} (hn : 0 < N)
    (H : Enumeration ι P (order N) N (cost M k (order N)) rate A B e)
    (hm : 0 ≤ M) (ha : 0 ≤ A) (hb : 1 ≤ B) :
    variance P (order N) / signal N ^ 2 ≤ upper M k (overlapConstant A B e) (order N) := by
  let t := order N
  let x := rate^t / N
  let C := overlapConstant A B e
  have hr : 6 ≤ rate := by linarith [rate_bounds.1]
  have hx := variance_estimate H (by positivity) (by unfold cost; positivity) hr hb ha
  have h1 : sparse t N ≤ 516 * (49/50:ℝ)^t * x^2 := by rw [sparse_eq]; exact sparse_rates hn
  have h2 : 0 ≤ budgetCost M k t := by unfold budgetCost cost polyWeight; positivity
  have h3 : x^2 ≤ (signal N)^2 := by
    change x^2 ≤ (((t+1:ℝ)^2)*x)^2
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (one_le_pow₀ (by simp)))
  have h4 : C * ((t+1:ℝ) * rate^t / N)^2 =
      C * (1/(t+1:ℝ))^2 * signal N ^ 2 := by
    change C * ((t+1:ℝ) * rate^t / N)^2 =
      C * (1/(t+1:ℝ))^2 * (((t+1:ℝ)^2)*(rate^t/N))^2
    have h0 : 0 < (t+1:ℝ) := by positivity
    field_simp
  rw [div_le_iff₀ (sq_pos_of_pos (signal_pos hn)),upper,add_mul]
  refine hx.trans (add_le_add ?_ h4.le)
  calc
    budgetCost M k t * sparse t N ≤
        budgetCost M k t * (516 * (49/50:ℝ)^t * (signal N)^2) :=
      mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) h2
    _ = _ := by simp only [t,mul_assoc]

theorem relative_variance {size : ℕ → ℕ} (P : ∀ N, Law (Pairing (size N) 9))
    (hm : 0 ≤ M) (ha : 0 ≤ A) (hb : 1 ≤ B)
    (h : ∀ᶠ N in atTop,
      Nonempty (Enumeration ι (P N) (order N) N (cost M k (order N)) rate A B e)) :
    Tendsto (fun N => variance (P N) (order N) / signal N ^ 2) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall (fun N =>
    div_nonneg (variance_nonneg _ _) (sq_nonneg _))) ?_
    ((upper_decay M k (overlapConstant A B e)).comp order_grows)
  filter_upwards [h,eventually_gt_atTop 0] with N hN hn
  exact normalized hn hN.some hm ha hb

end Virial.RandomMatching.Bicycle
