import Virial.RandomExponent

/-!
From entropy estimates to decay of the amplitudes.

Both binomial estimates are proved for the actual natural binomial
coefficients. The remaining hypothesis in the natural-parameter result is
the coefficient majorant at the chosen evaluation point.
-/

noncomputable section
open Finset

namespace Virial.RandomMatching

/-! ### Binomial estimates -/

/-- An upper estimate complementary to mathlib's lower Stirling bound. -/
private lemma log_factorial_upper {k : ℕ} (hk : 0 < k) :
    Real.log (k.factorial : ℝ) ≤
      (k : ℝ) * Real.log k - k + Real.log k / 2 + 1 := by
  have h : Real.log (Stirling.stirlingSeq k) ≤ Real.log (Stirling.stirlingSeq 1) := by
    cases k with
    | zero => omega
    | succ k => exact Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  rw [Stirling.log_stirlingSeq_formula, Stirling.stirlingSeq_one,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (k : ℝ) ≠ 0),
    Real.log_div (by positivity : (k : ℝ) ≠ 0) (Real.exp_pos 1).ne',
    Real.log_div (Real.exp_pos 1).ne' (by positivity : Real.sqrt 2 ≠ 0),
    Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.log_exp] at h
  linarith only [h]

private lemma entropy_nat {N j : ℕ} (hj : 0 < j) (h : j < N) :
    (N : ℝ) * binEntropy ((j : ℝ) / N) =
      (N : ℝ) * Real.log N - (j : ℝ) * Real.log j -
      ((N - j : ℕ) : ℝ) * Real.log ((N - j : ℕ) : ℝ) := by
  have hj₀ : 0 < (j : ℝ) := by exact_mod_cast hj
  have hjN : (j : ℝ) < N := by exact_mod_cast h
  have hN := hj₀.trans hjN
  have hd : 1 - (j : ℝ) / N = ((N : ℝ) - j) / N := by
    rw [sub_div, div_self hN.ne']
  unfold binEntropy
  rw [Nat.cast_sub h.le, hd, Real.log_div hj₀.ne' hN.ne',
    Real.log_div (sub_pos.mpr hjN).ne' hN.ne']
  field_simp
  ring

/-- A global Stirling bound with explicit constant exp(-2). -/
theorem choose_entropy_lower {N j : ℕ} (hj : 0 < j) (h : j < N) :
    Real.exp ((N : ℝ) * binEntropy ((j : ℝ) / N)) /
      (Real.exp 2 * Real.sqrt j) ≤ (N.choose j : ℝ) := by
  have hN := hj.trans h
  have hk : 0 < N - j := by omega
  have hc : 0 < (N.choose j : ℝ) := by exact_mod_cast Nat.choose_pos h.le
  have hj₀ : 0 < (j : ℝ) := by exact_mod_cast hj
  have hk₀ : 0 < ((N - j : ℕ) : ℝ) := by exact_mod_cast hk
  have hjf : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hkf : 0 < ((N - j).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (N-j)
  have hf : (N.choose j : ℝ) * j.factorial * (N - j).factorial = N.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h.le
  have hf' := congrArg Real.log hf
  rw [Real.log_mul (mul_pos hc hjf).ne' hkf.ne', Real.log_mul hc.ne' hjf.ne'] at hf'
  have hm : Real.log ((N - j : ℕ) : ℝ) ≤ Real.log N :=
    Real.log_le_log hk₀ (by exact_mod_cast Nat.sub_le N j)
  have hp : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  refine (Real.log_le_log_iff (by positivity) hc).mp ?_
  rw [Real.log_div (Real.exp_pos _).ne' (mul_pos (Real.exp_pos 2) (Real.sqrt_pos.mpr hj₀)).ne',
    Real.log_mul (Real.exp_pos 2).ne' (Real.sqrt_pos.mpr hj₀).ne',
    Real.log_sqrt hj₀.le, Real.log_exp, Real.log_exp, entropy_nat hj h]
  have hsub : ((N - j : ℕ) : ℝ) = (N : ℝ) - j := Nat.cast_sub h.le
  linarith only [hf', hm, hp, hsub, Stirling.le_log_factorial_stirling hN.ne',
    log_factorial_upper hj, log_factorial_upper hk]

/-- Each binomial probability is at most one. -/
theorem choose_entropy_upper {N j : ℕ} (hj : 0 < j) (h : j < N) :
    (N.choose j : ℝ) ≤ Real.exp ((N : ℝ) * binEntropy ((j : ℝ) / N)) := by
  let p := (j : ℝ) / N
  have hj₀ : 0 < (j : ℝ) := by exact_mod_cast hj
  have hjN : (j : ℝ) < N := by exact_mod_cast h
  have hN := hj₀.trans hjN
  have hp : 0 < p := div_pos hj₀ hN
  have hp' : 0 < 1 - p := sub_pos.mpr ((div_lt_one hN).mpr hjN)
  have hc : 0 < (N.choose j : ℝ) := by exact_mod_cast Nat.choose_pos h.le
  have hs : p^j * (1 - p)^(N-j) * (N.choose j : ℝ) ≤ 1 := by
    calc
      _ ≤ ∑ i ∈ range (N + 1), p^i * (1 - p)^(N-i) * (N.choose i : ℝ) := by
        exact single_le_sum (f := fun i : ℕ => p^i * (1 - p)^(N-i) * (N.choose i : ℝ))
          (fun _ _ => by positivity) (mem_range.mpr (by omega : j < N + 1))
      _ = 1 := by rw [← add_pow, show p + (1 - p) = 1 by ring, one_pow]
  have hs' := Real.log_le_log (by positivity) hs
  rw [Real.log_mul (by positivity : p^j * (1 - p)^(N-j) ≠ 0) hc.ne',
    Real.log_mul (pow_pos hp j).ne' (pow_pos hp' (N-j)).ne', Real.log_pow, Real.log_pow,
    Real.log_one] at hs'
  have he : (N : ℝ) * p = j := mul_div_cancel₀ _ hN.ne'
  have he' : (N : ℝ) * (1 - p) = ↑(N - j : ℕ) := by
    rw [mul_sub, mul_one, he, Nat.cast_sub h.le]
  apply (Real.log_le_log_iff hc (Real.exp_pos _)).mp
  rw [Real.log_exp]
  change Real.log (N.choose j : ℝ) ≤ (N : ℝ) * (-p * Real.log p - (1 - p) * Real.log (1 - p))
  rw [mul_sub, ← mul_assoc, mul_neg, he, ← mul_assoc, he']
  linarith only [hs']

/-! ### Evaluation bound -/

/-- The displayed rational majorant evaluated at v. The exponent qn-j
is real to allow real q. It agrees with a natural power for integral q. -/
def amplitudeEval (q : ℝ) (n j : ℕ) (v : ℝ) : ℝ :=
  ((1 + (q - 1) * v) / ((1 - v) * (1 + q * v))) /
    (((q + 1) * v)^j * (1 - v)^(q * n - j : ℝ) * (1 + q * v)^(n - j))

private def evalExpense (q n j v : ℝ) : ℝ :=
  j * Real.log ((q + 1) * v) +
  (q * n - j) * Real.log (1 - v) + (n - j) * Real.log (1 + q * v)

private lemma saddle_half {q x : ℝ} (hq : 2 ≤ q) (hx : 0 < x) (hx₁ : x ≤ 1) :
    0 < saddle q x ∧ saddle q x ≤ 1 / 2 := by
  have hq₀ : 0 < q := by linarith
  have hd : 4 ≤ q * (q + 1 - x) := by
    calc
      (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ q * (q + 1 - x) := mul_le_mul hq (by linarith) (by norm_num) hq₀.le
  have hd₀ : 0 < q * (q + 1 - x) := by linarith
  have hp : 0 < saddle q x := Real.sqrt_pos.mpr (div_pos hx hd₀)
  have hs : (saddle q x)^2 ≤ 1 / 4 := by
    unfold saddle
    rw [Real.sq_sqrt (div_pos hx hd₀).le, div_le_iff₀ hd₀]
    linarith
  exact ⟨hp, by nlinarith⟩

private lemma amplitudeEval_le {q v : ℝ} {n j : ℕ} (hq : 2 ≤ q)
    (hv : 0 < v) (hu : v ≤ 1 / 2) (hjn : j ≤ n) :
    amplitudeEval q n j v ≤ 2 / Real.exp (evalExpense q n j v) := by
  have hq₀ : 0 < q := by linarith
  have h₁ : 0 < 1 - v := by linarith
  have h₂ : 0 < 1 + q * v := by positivity
  have h₃ : 0 < (q + 1) * v := by positivity
  have hpre : (1 + (q - 1) * v) / ((1 - v) * (1 + q * v)) ≤ 2 := by
    rw [div_le_iff₀ (mul_pos h₁ h₂)]
    nlinarith [mul_nonneg (show 0 ≤ 1 - 2*v by linarith) h₂.le]
  have hden : ((q + 1) * v)^j * (1 - v)^(q * n - j : ℝ) * (1 + q * v)^(n-j) =
      Real.exp (evalExpense q n j v) := by
    calc
      _ = Real.exp (Real.log (((q + 1) * v)^j * (1 - v)^(q * n - j : ℝ) *
          (1 + q * v)^(n-j))) := (Real.exp_log (by positivity)).symm
      _ = _ := by
        congr 1
        unfold evalExpense
        rw [Real.log_mul, Real.log_mul, Real.log_pow, Real.log_rpow h₁, Real.log_pow,
          Nat.cast_sub hjn] <;> positivity
  unfold amplitudeEval
  rw [hden]
  exact div_le_div_of_nonneg_right hpre (Real.exp_pos _).le

private lemma root_bound {D a : ℝ} (h : D ≤ Real.exp a) :
    Real.sqrt D ≤ Real.exp (a / 2) := by
  have he : Real.exp a = Real.exp (a / 2)^2 := by
    rw [sq, ← Real.exp_add, show a / 2 + a / 2 = a by ring]
  rw [he] at h
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (Real.exp_pos _).le)

private lemma combine_amplitude {D S C A B E R : ℝ} (hR : 0 < R)
    (hD : D ≤ Real.exp A) (hC : Real.exp B / R ≤ C) (hS : S ≤ 2 / Real.exp E) :
    Real.sqrt D * S / C ≤ 2 * R * Real.exp (A / 2 - B - E) := by
  have hC₀ := (div_pos (Real.exp_pos B) hR).trans_le hC
  calc
    _ ≤ Real.exp (A/2) * (2 / Real.exp E) / C := by
      exact div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hS (Real.sqrt_nonneg D)).trans
          (mul_le_mul_of_nonneg_right (root_bound hD) (by positivity))) hC₀.le
    _ ≤ Real.exp (A/2) * (2 / Real.exp E) / (Real.exp B / R) :=
      div_le_div_of_nonneg_left (by positivity) (div_pos (Real.exp_pos B) hR) hC
    _ = _ := by rw [Real.exp_sub, Real.exp_sub, div_div_eq_mul_div]; ring

private lemma exponent_identity {q n j x : ℝ} (hx : n * x = j) :
    (q + 1) * n * binEntropy (x / (q + 1)) / 2 - q * n * binEntropy (x / q) -
      evalExpense q n j (saddle q x) = n * Phi q x := by
  unfold evalExpense Phi
  rw [← hx]
  ring

/-- Retain an arbitrary upper bound on the exponential factor. -/
theorem amplitude_le_of_exp {q : ℝ} {n j : ℕ} (hq : 2 ≤ q) (hj : 1 ≤ j) (hjn : j ≤ n)
    {D S C R : ℝ}
    (hR : Real.exp ((n : ℝ) * Phi q ((j : ℝ) / n)) ≤ R)
    (hD : D ≤ Real.exp ((q + 1) * n * binEntropy ((j : ℝ) / n / (q + 1))))
    (hC : Real.exp (q * n * binEntropy ((j : ℝ) / n / q)) /
      (Real.exp 2 * Real.sqrt j) ≤ C)
    (hS : S ≤ amplitudeEval q n j (saddle q ((j : ℝ) / n))) :
    Real.sqrt D * S / C ≤
      2 * Real.exp 2 * Real.sqrt j * R := by
  have hn : 0 < n := by omega
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hj₀ : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  obtain ⟨hv, hu⟩ := saddle_half hq (div_pos hj₀ hn₀)
    ((div_le_one hn₀).mpr (by exact_mod_cast hjn))
  have h := combine_amplitude (mul_pos (Real.exp_pos 2) (Real.sqrt_pos.mpr hj₀)) hD hC
    (hS.trans (amplitudeEval_le hq hv hu hjn))
  have hx : (n : ℝ) * ((j : ℝ) / n) = j := mul_div_cancel₀ _ hn₀.ne'
  rw [exponent_identity (q := q) hx, ← mul_assoc 2 (Real.exp 2) _] at h
  exact h.trans (mul_le_mul_of_nonneg_left hR (by positivity))

/-- Three real majorants imply a uniform geometric bound with constant 2 exp(2). -/
theorem amplitude_le {q : ℝ} {n j : ℕ} (hq : 2 ≤ q) (hj : 1 ≤ j) (hjn : j ≤ n)
    {D S C : ℝ}
    (hD : D ≤ Real.exp ((q + 1) * n * binEntropy ((j : ℝ) / n / (q + 1))))
    (hC : Real.exp (q * n * binEntropy ((j : ℝ) / n / q)) /
      (Real.exp 2 * Real.sqrt j) ≤ C)
    (hS : S ≤ amplitudeEval q n j (saddle q ((j : ℝ) / n))) :
    Real.sqrt D * S / C ≤
      2 * Real.exp 2 * Real.sqrt j * (2 * Real.sqrt q / (q + 1))^j :=
  amplitude_le_of_exp hq hj hjn (exp_phi_le hq (by omega) hjn) hD hC hS

/-- The same estimate with the actual level dimension and binomial denominator. -/
theorem amplitude_nat_le_of_exp {q n j : ℕ} (hq : 2 ≤ q) (hj : 1 ≤ j) (hjn : j ≤ n)
    {S R : ℝ} (hR : Real.exp ((n : ℝ) * Phi q ((j : ℝ) / n)) ≤ R)
    (hS : S ≤ amplitudeEval q n j (saddle q ((j : ℝ) / n))) :
    Real.sqrt ((((q + 1) * n).choose j : ℝ) - (((q + 1) * n).choose (j - 1) : ℝ)) *
      S / ((q * n).choose j : ℝ) ≤
      2 * Real.exp 2 * Real.sqrt j * R := by
  have hqn : j < q * n := by
    have hmul := Nat.mul_le_mul_right n hq
    omega
  have hrn : j < (q + 1) * n := by rw [Nat.add_mul, one_mul]; omega
  refine amplitude_le_of_exp (q := (q : ℝ)) (by exact_mod_cast hq) hj hjn hR ?_ ?_ hS
  · refine (sub_le_self _ (by positivity : 0 ≤ (((q+1) * n).choose (j-1) : ℝ))).trans ?_
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_mul_eq_div_div_swap] using
      choose_entropy_upper (by omega : 0 < j) hrn
  · simpa only [Nat.cast_mul, div_mul_eq_div_div_swap] using
      choose_entropy_lower (by omega : 0 < j) hqn

/-- For integral degree and the actual level dimension and binomial
denominator only the evaluation bound on S remains to be supplied. -/
theorem amplitude_nat_le {q n j : ℕ} (hq : 2 ≤ q) (hj : 1 ≤ j) (hjn : j ≤ n)
    {S : ℝ} (hS : S ≤ amplitudeEval q n j (saddle q ((j : ℝ) / n))) :
    Real.sqrt ((((q + 1) * n).choose j : ℝ) - (((q + 1) * n).choose (j - 1) : ℝ)) *
      S / ((q * n).choose j : ℝ) ≤
      2 * Real.exp 2 * Real.sqrt j * (2 * Real.sqrt q / ((q : ℝ) + 1))^j :=
  amplitude_nat_le_of_exp hq hj hjn
    (exp_phi_le (q := (q : ℝ)) (by exact_mod_cast hq) (by omega) hjn) hS

/-! ### The shifted logarithmic coefficients -/

/-- The expression for l times the degree-l coefficient of log Q. -/
def shiftedLogCoeff (q : ℝ) (n j l : ℕ) : ℝ :=
  (q * n - j + 1) * q^l + ((n : ℝ) - j + 1) * (-1 : ℝ)^l -
    ((q + 1) * n - j + 1) * (q - 1)^l

theorem shifted_log_nonneg {q : ℝ} {n j l : ℕ} (hq : 2 ≤ q) (hj : 1 ≤ j)
    (hjn : j ≤ n) (hl : 1 ≤ l) : 0 ≤ shiftedLogCoeff q n j l := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, l = k + 1 := ⟨l - 1, by omega⟩
  have hq₀ : 0 < q := by linarith
  have hq₁ : 1 ≤ q := by linarith
  have hq' := sub_nonneg.mpr hq₁
  have hj₀ : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hnj : (j : ℝ) ≤ n := by exact_mod_cast hjn
  have hn : 0 ≤ (n : ℝ) - j + 1 := by linarith
  have hm : 0 ≤ (j : ℝ) - 1 := by linarith
  have hp : 0 ≤ q^k - (q - 1)^k :=
    sub_nonneg.mpr (pow_le_pow_left₀ hq' (by linarith) k)
  have hc : 0 ≤ q^k - 1 := sub_nonneg.mpr (one_le_pow₀ hq₁)
  have hs : 0 ≤ 1 + (-1 : ℝ)^(k+1) := by
    have ha : |(-1 : ℝ)^(k+1)| ≤ 1 := by simp [abs_pow]
    linarith [(abs_le.mp ha).1]
  have he : shiftedLogCoeff q n j (k + 1) =
      ((n : ℝ) - j + 1) *
        ((q + 1) * (q - 1) * (q^k - (q - 1)^k) + (q^k - 1) + (1 + (-1 : ℝ)^(k+1))) +
      ((j : ℝ) - 1) * (q * (q - 1) * (q^k - (q - 1)^k)) := by
    unfold shiftedLogCoeff
    rw [pow_succ q k, pow_succ (q - 1) k]
    ring
  rw [he]
  exact add_nonneg
    (mul_nonneg hn (add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (by positivity) hq') hp) hc) hs))
    (mul_nonneg hm (mul_nonneg (mul_nonneg hq₀.le hq') hp))

/-- If the coefficients satisfy the recurrence from Q' = Q (log Q)',
nonnegativity follows at every degree. -/
theorem shifted_coeff_nonneg {q : ℝ} {n j : ℕ} (hq : 2 ≤ q) (hj : 1 ≤ j)
    (hjn : j ≤ n) {a : ℕ → ℝ} (h₀ : 0 ≤ a 0)
    (hrec : ∀ m : ℕ, ((m : ℝ) + 1) * a (m + 1) =
      ∑ t ∈ range (m + 1), shiftedLogCoeff q n j (t + 1) * a (m - t)) :
    ∀ m, 0 ≤ a m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => exact h₀
    | succ m =>
      apply (mul_le_mul_iff_right₀ (by positivity : 0 < (m : ℝ) + 1)).mp
      rw [mul_zero, hrec m]
      exact sum_nonneg fun t _ =>
        mul_nonneg (shifted_log_nonneg hq hj hjn (Nat.succ_pos t)) (ih (m-t) (by omega))

end Virial.RandomMatching
