import Virial.RandomBound

/-!
# The degree-nine growth rate and an odd order for every sheet count

Here 8 is the branching number, 49/50 the retention, and
3(1+sqrt 17)/2 the singular value of interest. A block of four
orders corresponds to multiplying the sheet count by 512.
-/
noncomputable section
open Filter Topology
namespace Virial.RandomMatching.Bicycle

def sigma : ℝ := 3*(1+Real.sqrt 17)/2
def root : ℝ := (sigma + Real.sqrt (sigma^2-32))/2
def rate : ℝ := 49/50*root

theorem sigma_bounds : 7684/1000 < sigma ∧ sigma < 7685/1000 := by
  have hs : 4123/1000 < Real.sqrt 17 ∧ Real.sqrt 17 < 41232/10000 := by
    constructor <;> nlinarith [Real.sqrt_nonneg 17, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)]
  unfold sigma
  constructor <;> linarith

theorem root_bounds : 644/100 < root ∧ root < 645/100 := by
  obtain ⟨h1,h2⟩ := sigma_bounds
  have hv : 27 < sigma^2-32 := by nlinarith
  have hz : 0 ≤ sigma^2-32 := by linarith
  have h3 : 5196/1000 < Real.sqrt (sigma^2-32) ∧ Real.sqrt (sigma^2-32) < 521/100 := by
    constructor <;> nlinarith [Real.sqrt_nonneg (sigma^2-32),Real.sq_sqrt hz]
  unfold root
  constructor <;> linarith

theorem root_equation : root^2 + 8 = sigma * root := by
  obtain ⟨h,_⟩ := sigma_bounds
  have he := Real.sq_sqrt (show 0 ≤ sigma^2-32 by nlinarith)
  unfold root
  linear_combination he/4

theorem rate_bounds : 63/10 < rate ∧ rate < 8 := by
  unfold rate
  constructor <;> linarith [root_bounds.1,root_bounds.2]

theorem threshold : (8:ℝ)^7 < rate^8 := by
  have h := pow_le_pow_left₀ (by norm_num) rate_bounds.1.le 8
  exact lt_of_lt_of_le (by norm_num) h

def order (N : ℕ) : ℕ := 4 * Nat.log 512 N + 1

theorem odd_order (N : ℕ) : Odd (order N) := by
  exact ⟨2*Nat.log 512 N,by unfold order; omega⟩

theorem order_grows : Tendsto order atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (512^k)] with N hN
  have hl : k ≤ Nat.log 512 N := Nat.le_log_of_pow_le (by decide) hN
  unfold order
  omega

theorem order_window {N : ℕ} (hn : 0 < N) :
    (4:ℝ)^(order N) ≤ 4*N ∧ (N:ℝ) ≤ 512*(24/5:ℝ)^(order N) := by
  have hlo : (512:ℝ)^(Nat.log 512 N) ≤ (N:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 512 hn.ne'
  have hhi : (N:ℝ) < (512:ℝ)^(Nat.log 512 N+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 512) N
  unfold order
  constructor
  · rw [pow_succ,pow_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by norm_num : 0 ≤ (4:ℝ)^4) (by norm_num : (4:ℝ)^4 ≤ 512) _).trans hlo)
      (by norm_num)
  · rw [pow_succ'] at hhi
    refine hhi.le.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [pow_succ,pow_mul]
    exact (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 512)
      (by norm_num : (512:ℝ) ≤ (24/5:ℝ)^4) _).trans
      (le_mul_of_one_le_right (by positivity) (by norm_num))

theorem poly_decay (p : ℕ) :
    Tendsto (fun t : ℕ => (t:ℝ)^p * (49/50:ℝ)^t) atTop (𝓝 0) := by
  have hs : Summable fun t : ℕ => (t:ℝ)^p * (49/50:ℝ)^t := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one p
      (by norm_num : ‖(49/50:ℝ)‖ < 1)
  exact hs.tendsto_atTop_zero

/-- Diagonal and extra-excess costs after extracting the square of r^t/N. -/
theorem sparse_rates {N : ℕ} (hn : 0 < N) :
    let t := order N
    (8:ℝ)^t / N + 8^(2*t)/(N:ℝ)^3 ≤
      516 * (49/50:ℝ)^t * (rate^t / N)^2 := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  obtain ⟨hl,hu⟩ := order_window hn
  let t := order N
  have hr := rate_bounds.1
  have h1 : (8:ℝ)^t * N ≤ 512 * ((49/50:ℝ)*rate^2)^t := by
    calc
      _ ≤ 8^t * (512 * (24/5:ℝ)^t) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = 512 * ((8:ℝ)*(24/5))^t := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (by nlinarith) _) (by norm_num)
  have h2 : (8:ℝ)^(2*t) ≤ 4 * ((49/50:ℝ)*rate^2)^t * N := by
    calc
      _ = (16:ℝ)^t * 4^t := by rw [pow_mul,← mul_pow]; norm_num
      _ ≤ ((49/50:ℝ)*rate^2)^t * (4*N) := mul_le_mul
        (pow_le_pow_left₀ (by norm_num) (by nlinarith) _) hl (by positivity) (by positivity)
      _ = _ := by ring
  have hpow : ((49/50:ℝ)*rate^2)^t = (49/50:ℝ)^t * (rate^t)^2 := by
    rw [mul_pow,← pow_mul,Nat.mul_comm 2 t,pow_mul]
  rw [hpow] at h1 h2
  change (8:ℝ)^t / N + 8^(2*t)/(N:ℝ)^3 ≤ 516 * (49/50:ℝ)^t * (rate^t / N)^2
  have h1' := mul_le_mul_of_nonneg_right h1 hn'.le
  field_simp
  linarith only [h1',h2]

end Virial.RandomMatching.Bicycle
