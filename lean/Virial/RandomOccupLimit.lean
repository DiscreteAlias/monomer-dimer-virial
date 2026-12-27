import Virial.RandomOccupBound
import Virial.RandomOccupScale
import Virial.RandomOccupMean

/-!
# Limiting expected counts of eligible and exceptional unions

At even sizes the leading term comes entirely from rows of size two.
At odd sizes the sum of all terms is lower order after squaring.
-/

noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching
namespace Occupancy

variable {r e a : ℕ}

private theorem squeeze_limit {f g h : ℕ → ℝ} {x : ℝ}
    (hf : Tendsto f atTop (𝓝 x)) (hh : Tendsto h atTop (𝓝 x))
    (hfg : ∀ᶠ n in atTop, f n ≤ g n) (hgh : ∀ᶠ n in atTop, g n ≤ h n) :
    Tendsto g atTop (𝓝 x) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [(tendsto_order.mp hf).1 b hb, hfg] with n h₁ h₂
    exact h₁.trans_le h₂
  · filter_upwards [(tendsto_order.mp hh).2 b hb, hgh] with n h₁ h₂
    exact h₂.trans_lt h₁

theorem double_limit (r a : ℕ) :
    Tendsto (fun n : ℕ => ((doubleSets n r (2*a)).card : ℝ) / (n:ℝ)^a)
      atTop (𝓝 (leading r a)) := by
  have h := (choose_limit (r := 1) (by decide) a).mul_const ((r.choose 2:ℝ)^a)
  simpa only [Nat.mul_one,Nat.cast_one,one_pow,div_mul_eq_mul_div,one_mul,
    card_doubleSets,Nat.cast_mul,Nat.cast_pow,leading] using h

theorem eligible_even_limit (r a : ℕ) :
    Tendsto (fun n : ℕ => ((eligibleSets n r (2*a)).card : ℝ) / (n:ℝ)^a)
      atTop (𝓝 (leading r a)) := by
  cases a with
  | zero => simpa only [Nat.mul_zero,zero_eq] using double_limit r 0
  | succ a =>
    let C := (a+1)*2^(a*r)
    have h := double_limit r (a+1)
    have hu := h.add (const_div_n C)
    rw [add_zero] at hu
    refine squeeze_limit h hu ?_ ?_
    · filter_upwards with n
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card (doubleSets_subset n r _))) (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
      have he := excess_bound (e := 2*(a+1)) (a := a) hn r (by omega)
      have hb : ((eligibleSets n r (2*(a+1))).card : ℝ) ≤
          ((doubleSets n r (2*(a+1))).card : ℝ) + (C:ℝ)*(n:ℝ)^a := by
        exact_mod_cast he
      refine (div_le_div_of_nonneg_right hb (pow_nonneg hp.le (a+1))).trans_eq ?_
      rw [add_div,pow_succ]
      congr 1
      field_simp

theorem eligible_odd_limit (r a : ℕ) :
    Tendsto (fun n : ℕ => ((eligibleSets n r (2*a+1)).card : ℝ)^2 / (n:ℝ)^(2*a+1))
      atTop (𝓝 0) := by
  let C := (a+1)*2^(a*r)
  refine squeeze_limit tendsto_const_nhds (const_div_n ((C:ℝ)^2)) ?_ ?_
  · filter_upwards with n
    positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
    have he := excess_bound (e := 2*a+1) (a := a) hn r (by omega)
    rw [card_doubleSets_odd,zero_add] at he
    have hb : ((eligibleSets n r (2*a+1)).card : ℝ) ≤ (C:ℝ)*(n:ℝ)^a := by
      exact_mod_cast he
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb 2)
      (pow_nonneg hp.le (2*a+1))).trans_eq ?_
    rw [pow_succ (n:ℝ) (2*a),mul_pow,← pow_mul,Nat.mul_comm a 2]
    field_simp

private theorem ratio_limit (hr : 0 < r) {f : ℕ → ℝ} {x : ℝ}
    (h : Tendsto (fun n : ℕ => (f n)^2 / (n:ℝ)^e) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => (f n)^2 / ((n*r).choose e : ℝ))
      atTop (𝓝 (x / ((r:ℝ)^e / e.factorial))) := by
  have hp : (0:ℝ) < e.factorial := Nat.cast_pos.mpr (Nat.factorial_pos e)
  refine (h.div (choose_limit hr e) (by positivity)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  change (f n)^2 / (n:ℝ)^e / (((n*r).choose e : ℝ) / (n:ℝ)^e) = _
  rw [div_div_eq_mul_div, div_mul_cancel₀ _ (by positivity)]

private theorem ratio_even (hr : 0 < r) {f : ℕ → ℝ}
    (h : Tendsto (fun n : ℕ => f n / (n:ℝ)^a) atTop (𝓝 (leading r a))) :
    Tendsto (fun n : ℕ => (f n)^2 / ((n*r).choose (2*a) : ℝ))
      atTop (𝓝 (evenValue r a)) := by
  apply ratio_limit hr
  simpa only [div_pow, ← pow_mul, Nat.mul_comm a 2] using h.pow 2

end Occupancy

open Occupancy

theorem occupancy_limits {r : ℕ} (hr : 3 ≤ r) (e : ℕ) :
    ∃ x : ℝ, x ≤ ((r:ℝ)-1)^e ∧
      Tendsto (fun n => pairAvg (fun p : Pairing n r => ((eligiblePairs p e).card : ℝ)))
        atTop (𝓝 x) ∧
      Tendsto (fun n => pairAvg (fun p : Pairing n r => ((doublePairs p e).card : ℝ)))
        atTop (𝓝 x) := by
  have hp : 0 < r := by omega
  simp only [pairAvg_eligiblePairs, pairAvg_doublePairs]
  by_cases he : e = 2*(e/2)
  · obtain ⟨a,rfl⟩ : ∃ a, e = 2*a := ⟨e/2,he⟩
    exact ⟨evenValue r a, evenValue_le hr a,
      ratio_even hp (eligible_even_limit r a), ratio_even hp (double_limit r a)⟩
  · obtain ⟨a,rfl⟩ : ∃ a, e = 2*a+1 := ⟨e/2,by omega⟩
    have hp' : (3:ℝ) ≤ r := by exact_mod_cast hr
    refine ⟨0,pow_nonneg (by linarith) _,?_,?_⟩
    · simpa only [zero_div] using ratio_limit hp (eligible_odd_limit r a)
    · simp only [card_doubleSets_odd,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_div]
      exact tendsto_const_nhds

theorem eligiblePairs_limit {r : ℕ} (hr : 3 ≤ r) (e : ℕ) :
    ∃ x : ℝ, x ≤ ((r:ℝ)-1)^e ∧
      Tendsto (fun n => pairAvg (fun p : Pairing n r => ((eligiblePairs p e).card : ℝ)))
        atTop (𝓝 x) := by
  obtain ⟨x,hx,h,_⟩ := occupancy_limits hr e
  exact ⟨x,hx,h⟩

theorem exceptionalPairs_limit {r : ℕ} (hr : 3 ≤ r) (e : ℕ) :
    Tendsto (fun n => pairAvg (fun p : Pairing n r => ((exceptionalPairs p e).card : ℝ)))
      atTop (𝓝 0) := by
  obtain ⟨x,_,h₁,h₂⟩ := occupancy_limits hr e
  simpa only [pairAvg_exceptionalPairs,pairAvg_eligiblePairs,pairAvg_doublePairs,sub_self]
    using h₁.sub h₂

end Virial.RandomMatching
