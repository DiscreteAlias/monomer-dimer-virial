import Virial.RandomOccup

/-!
# Binomial normalizations at a fixed number of selected stubs
-/

noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching.Occupancy

variable {r : ℕ}

theorem const_div_n (x : ℝ) :
    Tendsto (fun n : ℕ => x / (n : ℝ)) atTop (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem desc_limit (hr : 0 < r) (k : ℕ) :
    Tendsto (fun n : ℕ => ((n*r).descFactorial k : ℝ) / (n : ℝ)^k)
      atTop (𝓝 ((r : ℝ)^k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht : Tendsto (fun n : ℕ => (r:ℝ) - (k:ℝ) / n) atTop (𝓝 (r:ℝ)) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := (r:ℝ))).sub (const_div_n k)
    rw [pow_succ' (r:ℝ)]
    refine (ht.mul ih).congr' ?_
    filter_upwards [eventually_ge_atTop (k+1)] with n hn
    have hk : k ≤ n*r := le_trans (by omega : k ≤ n) (Nat.le_mul_of_pos_right n hr)
    have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_mul, pow_succ']
    field_simp
    <;> ring

theorem choose_limit (hr : 0 < r) (k : ℕ) :
    Tendsto (fun n : ℕ => ((n*r).choose k : ℝ) / (n : ℝ)^k)
      atTop (𝓝 ((r : ℝ)^k / k.factorial)) := by
  have hf : (k.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
  refine ((desc_limit hr k).div_const (k.factorial : ℝ)).congr' ?_
  filter_upwards with n
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, div_right_comm,
    mul_div_cancel_left₀ _ hf]

def leading (r a : ℕ) : ℝ := (r.choose 2 : ℝ)^a / a.factorial

def evenValue (r a : ℕ) : ℝ :=
  (leading r a)^2 / ((r:ℝ)^(2*a) / (2*a).factorial)

private theorem choose_two (hr : 0 < r) :
    (r.choose 2 : ℝ) = (r:ℝ) * ((r:ℝ)-1) / 2 := by
  have h : (r-1)*r = 2*r.choose 2 := by
    calc
      _ = r.descFactorial (1+1) := by rw [Nat.descFactorial_succ, Nat.descFactorial_one]
      _ = _ := Nat.descFactorial_eq_factorial_mul_choose r 2
  have h' : ((r:ℝ)-1) * r = 2 * (r.choose 2 : ℝ) := by
    have hu := congrArg (fun k : ℕ => (k:ℝ)) h
    simp only [Nat.cast_mul, Nat.cast_sub hr, Nat.cast_one, Nat.cast_ofNat] at hu
    exact hu
  linarith only [h']

theorem evenValue_eq (hr : 0 < r) (a : ℕ) :
    evenValue r a = ((2*a).choose a : ℝ) / 2^(2*a) * ((r:ℝ)-1)^(2*a) := by
  have hf : ((2*a).factorial : ℝ) = ((2*a).choose a : ℝ) * a.factorial * a.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show a ≤ 2*a by omega)
    rw [show 2*a-a = a by omega] at h
    exact_mod_cast h.symm
  have hp : (0:ℝ) < r := by exact_mod_cast hr
  have ha : (0:ℝ) < a.factorial := Nat.cast_pos.mpr (Nat.factorial_pos a)
  unfold evenValue leading
  rw [div_pow, ← pow_mul, Nat.mul_comm a 2, choose_two hr, div_pow, mul_pow, hf,
    div_div_eq_mul_div]
  field_simp
  <;> ring

theorem evenValue_le (hr : 3 ≤ r) (a : ℕ) :
    evenValue r a ≤ ((r:ℝ)-1)^(2*a) := by
  have hc : ((2*a).choose a : ℝ) ≤ (2:ℝ)^(2*a) := by
    calc
      _ = (1:ℝ)^a * 1^(2*a-a) * ((2*a).choose a : ℝ) := by simp
      _ ≤ ∑ k ∈ range (2*a+1), (1:ℝ)^k * 1^(2*a-k) * ((2*a).choose k : ℝ) :=
        single_le_sum
          (f := fun k : ℕ => (1:ℝ)^k * 1^(2*a-k) * ((2*a).choose k : ℝ))
          (fun _ _ => by positivity) (mem_range.mpr (by omega : a < 2*a+1))
      _ = _ := by rw [← add_pow, show (1:ℝ)+1 = 2 by norm_num]
  have hp : (3:ℝ) ≤ r := by exact_mod_cast hr
  rw [evenValue_eq (by omega : 0 < r)]
  exact mul_le_of_le_one_left (pow_nonneg (by linarith) _)
    (div_le_one_of_le₀ hc (by positivity))

end Virial.RandomMatching.Occupancy
