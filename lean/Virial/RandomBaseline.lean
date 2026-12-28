import Virial.RandomCore

/-!
Lower bounds for the deterministic reference differences.

The derivative in the real parameter of the (m+1)-st difference of L is
m! divided by a falling factorial. The mean value theorem on intervals of
length one and one half recovers the two estimates used at the boundary.
-/

noncomputable section

namespace Virial.RandomMatching

private def logStep (m i : ℕ) (a : ℝ) : ℝ := diff (m + 1) (L a) i

private lemma logStep_zero (i : ℕ) (a : ℝ) :
    logStep 0 i a = Real.log (a - i) := by
  simp [logStep, diff, L, Finset.sum_range_succ]

private lemma logStep_succ (m i : ℕ) (a : ℝ) :
    logStep (m + 1) i a = logStep m (i + 1) a - logStep m i a := by
  rfl

private lemma logStep_shift (m i : ℕ) (a : ℝ) :
    logStep m (i + 1) a = logStep m i (a - 1) := by
  induction m generalizing i with
  | zero =>
    rw [logStep_zero, logStep_zero, Nat.cast_add_one]
    congr 1
    ring
  | succ m ih =>
    rw [logStep_succ, logStep_succ, ih (i + 1), ih i]

private def logKernel (m i : ℕ) (a : ℝ) : ℝ :=
  (m.factorial : ℝ) / (descPochhammer ℝ (m + 1)).eval (a - i)

private lemma reciprocal_step (m : ℕ) {x : ℝ} (hx : (m : ℝ) + 1 < x) :
    (m.factorial : ℝ) / (descPochhammer ℝ (m + 1)).eval (x - 1) -
      (m.factorial : ℝ) / (descPochhammer ℝ (m + 1)).eval x =
    ((m + 1).factorial : ℝ) / (descPochhammer ℝ (m + 2)).eval x := by
  have h₀ : 0 < (descPochhammer ℝ (m + 1)).eval (x - 1) :=
    descPochhammer_pos (by push_cast; linarith)
  have h₁ : 0 < (descPochhammer ℝ (m + 1)).eval x :=
    descPochhammer_pos (by push_cast; linarith)
  have h₂ : 0 < (descPochhammer ℝ (m + 2)).eval x :=
    descPochhammer_pos (by push_cast; linarith)
  have hL : (descPochhammer ℝ (m + 2)).eval x =
      (descPochhammer ℝ (m + 1)).eval (x - 1) * x := by
    rw [descPochhammer_succ_left ℝ (m + 1)]
    simp [Polynomial.eval_comp, mul_comm]
  have hR : (descPochhammer ℝ (m + 2)).eval x =
      (descPochhammer ℝ (m + 1)).eval x * (x - ↑(m + 1)) :=
    descPochhammer_succ_eval (m + 1) x
  rw [eq_div_iff h₂.ne', sub_mul]
  calc
    _ = (m.factorial : ℝ) * x - (m.factorial : ℝ) * (x - ↑(m + 1)) := by
      apply congrArg₂ (fun a b : ℝ => a - b)
      · rw [hL, ← mul_assoc, div_mul_cancel₀ _ h₀.ne']
      · rw [hR, ← mul_assoc, div_mul_cancel₀ _ h₁.ne']
    _ = _ := by rw [Nat.factorial_succ, Nat.cast_mul]; ring

private lemma logStep_deriv (m i : ℕ) {a : ℝ} (ha : (i : ℝ) + m < a) :
    HasDerivAt (logStep m i) (logKernel m i a) a := by
  induction m generalizing i with
  | zero =>
    rw [show logStep 0 i = fun x : ℝ => Real.log (x - i) from funext (logStep_zero i)]
    have hn : a - (i : ℝ) ≠ 0 := by push_cast at ha; linarith
    simpa [logKernel] using ((hasDerivAt_id' a).sub_const (i : ℝ)).log hn
  | succ m ih =>
    push_cast at ha
    have d₁ := ih (i + 1) (by push_cast; linarith)
    have d₀ := ih i (by linarith)
    have h : logKernel m (i + 1) a - logKernel m i a = logKernel (m + 1) i a := by
      unfold logKernel
      rw [Nat.cast_add_one, ← sub_sub]
      exact reciprocal_step m (by linarith)
    rw [← h]
    exact d₁.sub d₀

private lemma logKernel_nonneg (m i : ℕ) {a : ℝ} (ha : (i : ℝ) + m < a) :
    0 ≤ logKernel m i a := by
  unfold logKernel
  exact div_nonneg (by positivity) (descPochhammer_nonneg (by push_cast; linarith))

private lemma logStep_bound (m i : ℕ) {a b : ℝ}
    (hb : (i : ℝ) + m < b) (h : b < a) :
    logKernel m i a * (a - b) ≤ logStep m i a - logStep m i b := by
  have hc : ContinuousOn (logStep m i) (Set.Icc b a) := by
    intro x hx
    exact (logStep_deriv m i (lt_of_lt_of_le hb hx.1)).continuousAt.continuousWithinAt
  obtain ⟨x, hx, heq⟩ := exists_hasDerivAt_eq_slope (logStep m i) (logKernel m i) h hc
    (fun y hy => logStep_deriv m i (hb.trans hy.1))
  rw [← le_div_iff₀ (sub_pos.mpr h), ← heq]
  have hxa := hx.2
  have hix := hb.trans hx.1
  unfold logKernel
  refine div_le_div_of_nonneg_left (by positivity) ?_ ?_
  · exact descPochhammer_pos (by push_cast; linarith)
  · exact (monotoneOn_descPochhammer_eval (S := ℝ) (m + 1))
      (by rw [Set.mem_Ici]; push_cast; linarith)
      (by rw [Set.mem_Ici]; push_cast; linarith)
      (sub_le_sub_right hxa.le (i : ℝ))

private lemma logStep_neg_bound (m i : ℕ) {a : ℝ} (ha : (i : ℝ) + m + 1 < a) :
    logKernel m i a ≤ -logStep (m + 1) i a := by
  have h := logStep_bound m i (a := a) (b := a - 1) (by linarith) (by linarith)
  rw [sub_sub_cancel, mul_one] at h
  rw [logStep_succ, logStep_shift, neg_sub]
  exact h

private lemma logKernel_nat (m i n : ℕ) (hi : i ≤ n) :
    logKernel m i n = (m.factorial : ℝ) / (n - i).descFactorial (m + 1) := by
  unfold logKernel
  rw [← Nat.cast_sub hi, descPochhammer_eval_eq_descFactorial]

private lemma desc_cast_pos {x k : ℕ} (hk : k ≤ x) :
    0 < (x.descFactorial k : ℝ) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  exact_mod_cast Nat.mul_pos (Nat.factorial_pos k) (Nat.choose_pos hk)

private lemma logKernel_power (m i n : ℕ) (h : i + m < n) :
    (m.factorial : ℝ) / (n : ℝ) ^ (m + 1) ≤ logKernel m i n := by
  rw [logKernel_nat m i n (by omega)]
  refine div_le_div_of_nonneg_left (by positivity) (desc_cast_pos (by omega)) ?_
  exact_mod_cast (Nat.descFactorial_le (m + 1) (Nat.sub_le n i)).trans
    (Nat.descFactorial_le_pow n (m + 1))

private lemma scaled_floor (m x : ℕ) (h : m + 2 ≤ x) :
    1 / (2 * (↑(m + 2) : ℝ)^2 * ↑(x.choose (m + 2))) ≤
      ((m.factorial : ℝ) / x.descFactorial (m + 2)) * (1 / 2) := by
  have hc : 0 < (x.choose (m + 2) : ℝ) := by exact_mod_cast Nat.choose_pos h
  have hd := desc_cast_pos h
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hd, one_mul,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.factorial_succ (m + 1),
    Nat.factorial_succ m]
  push_cast
  have hv : 0 ≤ ((m : ℝ) + 2) * ↑m.factorial * ↑(x.choose (m + 2)) := by positivity
  linarith only [hv]

private lemma logKernel_scaled (m i n : ℕ) (h : i + (m + 2) ≤ n) :
    1 / (2 * (↑(m + 2) : ℝ)^2 * ↑((n - i).choose (m + 2))) ≤ logKernel m i n ∧
    1 / (2 * (↑(m + 2) : ℝ)^2 * ↑((n - i).choose (m + 2))) ≤
      logKernel (m + 1) i n * (1 / 2) := by
  have h₀ := scaled_floor m (n - i) (by omega)
  rw [logKernel_nat m i n (by omega), logKernel_nat (m + 1) i n (by omega)]
  constructor
  · refine h₀.trans ?_
    have hhalf : ((m.factorial : ℝ) / (n-i).descFactorial (m+2)) * (1/2) ≤
        (m.factorial : ℝ) / (n-i).descFactorial (m+2) :=
      mul_le_of_le_one_right (by positivity) (by norm_num)
    refine hhalf.trans ?_
    refine div_le_div_of_nonneg_left (by positivity) (desc_cast_pos (by omega)) ?_
    have h₁ : (n - i).descFactorial (m + 1) ≤ (n - i).descFactorial (m + 2) := by
      rw [Nat.descFactorial_succ (n - i) (m + 1)]
      exact Nat.le_mul_of_pos_left _ (by omega)
    exact_mod_cast h₁
  · refine h₀.trans (mul_le_mul_of_nonneg_right ?_ (by norm_num))
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Nat.factorial_le (Nat.le_succ m)

/-- Two complementary lower bounds, valid also at the last position i + k = n. -/
theorem ref_lower {n r i k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) (hik : i + k ≤ n)
    (f : ℕ → ℝ) (hf : f = dRef n r ∨ f = uRef n r) :
    ((k - 2).factorial : ℝ) / ((r : ℝ) * n)^(k - 1) ≤ diff k f i ∧
    1 / (2 * (k : ℝ)^2 * ↑((n - i).choose k)) ≤ diff k f i := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
  have hn : n < r * n := by
    have hprod := Nat.mul_le_mul_right n hr
    omega
  have hnr : (n : ℝ) < (r : ℝ) * n := by exact_mod_cast hn
  have hmi : (i : ℝ) + ↑(m + 2) ≤ n := by exact_mod_cast hik
  push_cast at hmi
  have hpow := logKernel_power m i (r * n) (by omega)
  rw [Nat.cast_mul] at hpow
  have hN := hpow.trans (logStep_neg_bound m i (a := (r : ℝ) * n) (by linarith))
  have hmono : logStep (m + 1) i n ≤ logStep (m + 1) i ((r : ℝ) * n) := by
    have h := logStep_bound (m + 1) i (by push_cast; linarith) hnr
    have h₀ := logKernel_nonneg (m + 1) i (a := (r : ℝ) * n) (by push_cast; linarith)
    exact sub_nonneg.mp ((mul_nonneg h₀ (sub_nonneg.mpr hnr.le)).trans h)
  have hh := logStep_bound (m + 1) i (a := (n : ℝ)) (b := (n : ℝ) - 1/2)
    (by push_cast; linarith) (by linarith)
  rw [sub_sub_cancel] at hh
  obtain ⟨hu, hd⟩ := logKernel_scaled m i n hik
  have hD := hd.trans hh
  have hU := hu.trans (logStep_neg_bound m i (a := (n : ℝ)) (by linarith))
  have hD₀ : 0 ≤ logStep (m + 1) i n - logStep (m + 1) i ((n : ℝ) - 1/2) :=
    le_trans (by positivity) hD
  have hN₀ : 0 ≤ -logStep (m + 1) i ((r : ℝ) * n) := le_trans (by positivity) hN
  rw [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega]
  rcases hf with rfl | rfl
  · have hd' : diff (m + 2) (dRef n r) i =
        logStep (m + 1) i n - logStep (m + 1) i ((n : ℝ) - 1/2) -
          logStep (m + 1) i ((r : ℝ) * n) := by
      unfold dRef logStep
      simp only [diff_sub]
    rw [hd']
    constructor <;> linarith only [hD, hN, hD₀, hN₀]
  · have hu' : diff (m + 2) (uRef n r) i =
        -2 * logStep (m + 1) i n + logStep (m + 1) i ((r : ℝ) * n) := by
      unfold uRef logStep
      simp only [diff_add, diff_mul]
    rw [hu']
    constructor <;> linarith only [hU, hN, hmono]

private theorem scaled_ker_pair (n m : ℕ) (hm : m+2 ≤ n) :
    (n.choose (m+2) : ℝ) * logKernel m 0 n =
      ((n:ℝ) - (m+1 : ℝ)) / (((m:ℝ)+2) * (m+1)) ∧
    (n.choose (m+2) : ℝ) * (logKernel (m+1) 0 n * (1/2)) =
      1 / (2 * ((m:ℝ)+2)) := by
  have hd := desc_cast_pos hm
  have hd' := desc_cast_pos (show m+1 ≤ n by omega)
  have he : (n.descFactorial (m+2) : ℝ) =
      ((n:ℝ) - (m+1:ℝ)) * (n.descFactorial (m+1) : ℝ) := by
    rw [Nat.descFactorial_succ n (m+1), Nat.cast_mul, Nat.cast_sub (by omega)]
    norm_num
  have hf : (n.descFactorial (m+2) : ℝ) =
      ((m:ℝ)+2) * (↑(m+1).factorial * (n.choose (m+2) : ℝ)) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.factorial_succ (m+1)]
    push_cast
    ring
  rw [logKernel_nat m 0 n (Nat.zero_le _), logKernel_nat (m+1) 0 n (Nat.zero_le _),
    Nat.sub_zero]
  constructor
  · have hh := he.symm.trans hf
    rw [Nat.factorial_succ m, Nat.cast_mul, Nat.cast_add_one] at hh
    field_simp
    linarith only [hh]
  · field_simp
    linarith only [hf]

/-- Sharp lower margins on the two scales, including the last possible order. -/
theorem scaled_margins {n r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) (hkn : k ≤ n) :
    ((n:ℝ) - k + 1) / ((k:ℝ) * (k-1)) ≤ coeff n (uRef n r) k ∧
    1 / (2 * (k:ℝ)) +
      n.choose k * (((k-2).factorial : ℝ) / ((r:ℝ)*n)^(k-1)) ≤ coeff n (dRef n r) k := by
  obtain ⟨m,rfl⟩ : ∃ m, k = m+2 := ⟨k-2,by omega⟩
  have hn : n < r*n := by have := Nat.mul_le_mul_right n hr; omega
  have hnr : (n:ℝ) < (r:ℝ)*n := by exact_mod_cast hn
  have hmn : (m:ℝ) + 2 ≤ n := by exact_mod_cast hkn
  have hN := logKernel_power m 0 (r*n) (by omega)
  rw [Nat.cast_mul] at hN
  have hN' := hN.trans (logStep_neg_bound m 0 (by push_cast; linarith))
  have hmono : logStep (m+1) 0 n ≤ logStep (m+1) 0 ((r:ℝ)*n) := by
    have h := logStep_bound (m+1) 0 (by push_cast; linarith) hnr
    have h₀ := logKernel_nonneg (m+1) 0 (a := (r:ℝ)*n) (by push_cast; linarith)
    exact sub_nonneg.mp ((mul_nonneg h₀ (sub_nonneg.mpr hnr.le)).trans h)
  have hu := logStep_neg_bound m 0 (a := (n:ℝ)) (by push_cast; linarith)
  have hd := logStep_bound (m+1) 0 (a := (n:ℝ)) (b := (n:ℝ)-1/2)
    (by push_cast; linarith) (by linarith)
  rw [sub_sub_cancel] at hd
  obtain ⟨h₁,h₂⟩ := scaled_ker_pair n m hkn
  have hc : 0 ≤ (n.choose (m+2) : ℝ) := by positivity
  constructor
  · have he : diff (m+2) (uRef n r) 0 =
        -2 * logStep (m+1) 0 n + logStep (m+1) 0 ((r:ℝ)*n) := by
      unfold uRef logStep
      simp only [diff_add, diff_mul]
    rw [coeff, he, show (↑(m+2):ℝ) = (m:ℝ)+2 by norm_num,
      show (m:ℝ)+2-1 = (m:ℝ)+1 by ring,
      show (n:ℝ)-((m:ℝ)+2)+1 = (n:ℝ)-((m:ℝ)+1) by ring, ← h₁]
    exact mul_le_mul_of_nonneg_left (by linarith only [hu,hmono]) hc
  · have he : diff (m+2) (dRef n r) 0 =
        logStep (m+1) 0 n - logStep (m+1) 0 ((n:ℝ)-1/2) - logStep (m+1) 0 ((r:ℝ)*n) := by
      unfold dRef logStep
      simp only [diff_sub]
    rw [coeff, he, show (↑(m+2):ℝ) = (m:ℝ)+2 by norm_num, ← h₂,
      show m+2-1 = m+1 by omega, show m+2-2 = m by omega, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [hd,hN']) hc

end Virial.RandomMatching
