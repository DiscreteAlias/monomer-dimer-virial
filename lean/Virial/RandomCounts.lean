import Virial.RandomCore

/-!
# Matching counts and their deterministic comparison

The complete graph has `2*n` vertices. The pairing mean is the expression in
Friedland, Krop and Markström, Lemma 4.5, equation (4.10) of arXiv:0801.2256.
The comparison here is algebraic. No probabilistic assumption on the counts is needed.
-/

noncomputable section
open Finset

namespace Virial.RandomMatching

/-- Matching count on the complete graph on `2*n` vertices. -/
def completeCount (n i : ℕ) : ℝ :=
  ((2 * n).descFactorial (2 * i) : ℝ) / ((i.factorial : ℝ) * (2 : ℝ)^i)

/-- Comparison counts for pairing `r*n` left stubs with `r*n` right stubs. -/
def pairingMean (n r i : ℕ) : ℝ :=
  (n.choose i : ℝ)^2 * i.factorial * (r : ℝ)^(2*i) / ((r*n).descFactorial i : ℝ)

def graphSeq (n r : ℕ) (m : ℕ → ℝ) (i : ℕ) : ℝ :=
  Real.log (m i / (r : ℝ)^i) - Real.log (completeCount n i / (2 * (n : ℝ) - 1)^i)

def virialSeq (m : ℕ → ℝ) (i : ℕ) : ℝ :=
  -Real.log ((i.factorial : ℝ) * m i)

def residual (n r : ℕ) (m : ℕ → ℝ) (i : ℕ) : ℝ :=
  Real.log (m i / pairingMean n r i)

private theorem fac_pos (i : ℕ) : 0 < (i.factorial : ℝ) := by
  exact_mod_cast Nat.factorial_pos i

private theorem desc_pos {a i : ℕ} (hi : i ≤ a) : 0 < (a.descFactorial i : ℝ) := by
  exact_mod_cast Nat.descFactorial_pos.mpr hi

private theorem binom_pos {n i : ℕ} (hi : i ≤ n) : 0 < (n.choose i : ℝ) := by
  exact_mod_cast Nat.choose_pos hi

theorem completeCount_pos {n i : ℕ} (hi : i ≤ n) : 0 < completeCount n i :=
  div_pos (desc_pos (Nat.mul_le_mul_left 2 hi))
    (mul_pos (fac_pos i) (pow_pos (by norm_num) _))

theorem pairingMean_pos {n r i : ℕ} (hr : 0 < r) (hi : i ≤ n) :
    0 < pairingMean n r i :=
  div_pos (mul_pos (mul_pos (pow_pos (binom_pos hi) _) (fac_pos i))
    (pow_pos (Nat.cast_pos.mpr hr) _)) (desc_pos (hi.trans (Nat.le_mul_of_pos_left n hr)))

theorem graphSeq_zero (n r : ℕ) {m : ℕ → ℝ} (h0 : m 0 = 1) : graphSeq n r m 0 = 0 := by
  simp [graphSeq, completeCount, h0]

theorem graphSeq_one {n r : ℕ} {m : ℕ → ℝ} (hn : 0 < n) (hr : 0 < r)
    (h1 : m 1 = (r : ℝ) * n) : graphSeq n r m 1 = 0 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have ht : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  have hK : completeCount n 1 = (n : ℝ) * (2 * (n : ℝ) - 1) := by
    have h : 1 ≤ 2 * n := by omega
    unfold completeCount
    rw [show (2 : ℕ) * 1 = 1 + 1 by decide, Nat.descFactorial_succ,
      Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub h]
    norm_num <;> ring
  rw [graphSeq, h1, hK, pow_one, pow_one, mul_div_cancel_left₀ _ hr'.ne',
    mul_div_cancel_right₀ _ ht, sub_self]

private theorem L_step (a : ℝ) (j : ℕ) :
    L a (j + 1) = L a j + Real.log (a - j) := by
  simp only [L, sum_range_succ]

theorem log_descFactorial {a i : ℕ} (hi : i ≤ a) :
    Real.log (a.descFactorial i : ℝ) = L a i := by
  induction i with
  | zero => simp [L]
  | succ j ih =>
    have hj : j < a := hi
    have hd : 0 < ((a - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj
    rw [Nat.descFactorial_succ, Nat.cast_mul, Real.log_mul hd.ne' (desc_pos hj.le).ne',
      Nat.cast_sub hj.le, ih hj.le, L_step, add_comm]

private theorem log_binom {n i : ℕ} (hi : i ≤ n) :
    Real.log (n.choose i : ℝ) = L n i - Real.log (i.factorial : ℝ) := by
  have h := log_descFactorial hi
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    Real.log_mul (fac_pos i).ne' (binom_pos hi).ne'] at h
  rw [← h]
  ring

/-- Split a falling factorial of length `2*i` into its even and odd factors. -/
theorem L_twice {n i : ℕ} (hi : i ≤ n) :
    L ((2 * n : ℕ) : ℝ) (2*i) =
      L n i + L ((n : ℝ) - 1/2) i + 2 * Real.log 2 * i := by
  induction i with
  | zero => simp [L]
  | succ j ih =>
    have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast hi
    have hp : 0 < (n : ℝ) - j := by linarith
    have hq : 0 < (n : ℝ) - 1/2 - j := by linarith
    have he : ((2*n : ℕ) : ℝ) - ((2*j : ℕ) : ℝ) = 2 * ((n : ℝ) - j) := by
      push_cast
      ring
    have ho : ((2*n : ℕ) : ℝ) - ((2*j+1 : ℕ) : ℝ) = 2 * ((n : ℝ) - 1/2 - j) := by
      push_cast
      ring
    have htwo : (2 : ℝ) ≠ 0 := by norm_num
    rw [Nat.mul_succ, L_step _ (2*j+1), L_step _ (2*j), ih (by omega),
      L_step (n : ℝ) j, L_step ((n : ℝ) - 1/2) j, he, ho,
      Real.log_mul htwo hp.ne', Real.log_mul htwo hq.ne']
    push_cast
    ring

theorem log_completeCount {n i : ℕ} (hi : i ≤ n) :
    Real.log (completeCount n i) =
      L n i + L ((n : ℝ) - 1/2) i + Real.log 2 * i - Real.log (i.factorial : ℝ) := by
  have h2 := Nat.mul_le_mul_left 2 hi
  have hp : 0 < (2 : ℝ)^i := by positivity
  rw [completeCount, Real.log_div (desc_pos h2).ne' (mul_pos (fac_pos i) hp).ne',
    Real.log_mul (fac_pos i).ne' hp.ne', Real.log_pow, log_descFactorial h2, L_twice hi]
  ring

theorem log_pairingMean {n r i : ℕ} (hr : 0 < r) (hi : i ≤ n) :
    Real.log (pairingMean n r i) =
      2 * L n i - Real.log (i.factorial : ℝ) + 2 * Real.log r * i - L ((r : ℝ) * n) i := by
  have hN := hi.trans (Nat.le_mul_of_pos_left n hr)
  have hp : 0 < (n.choose i : ℝ)^2 := pow_pos (binom_pos hi) _
  have hq := mul_pos hp (fac_pos i)
  have hpow : 0 < (r : ℝ)^(2*i) := pow_pos (Nat.cast_pos.mpr hr) _
  rw [pairingMean, Real.log_div (mul_pos hq hpow).ne' (desc_pos hN).ne',
    Real.log_mul hq.ne' hpow.ne', Real.log_mul hp.ne' (fac_pos i).ne',
    Real.log_pow, Real.log_pow, log_binom hi, log_descFactorial hN]
  push_cast
  ring

theorem graphSeq_eq {n r i : ℕ} {m : ℕ → ℝ} (hn : 0 < n) (hr : 0 < r)
    (hi : i ≤ n) (hm : 0 < m i) :
    graphSeq n r m i = (dRef n r i + residual n r m i) +
      (0 + (Real.log r + Real.log (2 * (n : ℝ) - 1) - Real.log 2) * i) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < 2 * (n : ℝ) - 1 := by linarith
  have hp : 0 < (r : ℝ)^i := pow_pos (Nat.cast_pos.mpr hr) _
  rw [graphSeq, dRef, residual, Real.log_div hm.ne' hp.ne',
    Real.log_div (completeCount_pos hi).ne' (pow_pos ht i).ne',
    Real.log_div hm.ne' (pairingMean_pos hr hi).ne',
    Real.log_pow, Real.log_pow, log_completeCount hi, log_pairingMean hr hi]
  ring

theorem virialSeq_eq {n r i : ℕ} {m : ℕ → ℝ} (hr : 0 < r)
    (hi : i ≤ n) (hm : 0 < m i) :
    virialSeq m i = (uRef n r i - residual n r m i) + (0 + (-2 * Real.log r) * i) := by
  rw [virialSeq, uRef, residual, Real.log_mul (fac_pos i).ne' hm.ne',
    Real.log_div hm.ne' (pairingMean_pos hr hi).ne', log_pairingMean hr hi]
  ring

theorem diff_graphSeq {n r i k : ℕ} {m : ℕ → ℝ} (hr : 0 < r)
    (hm : ∀ j, j ≤ n → 0 < m j) (hk : 2 ≤ k) (hik : i+k ≤ n) :
    diff k (graphSeq n r m) i = diff k (dRef n r) i + diff k (residual n r m) i := by
  let b := Real.log r + Real.log (2 * (n : ℝ) - 1) - Real.log 2
  calc
    _ = diff k (fun t => (dRef n r t + residual n r m t) + (0 + b * t)) i := by
      apply diff_congr
      intro t _ ht
      exact graphSeq_eq (by omega) hr (ht.trans hik) (hm t (ht.trans hik))
    _ = _ := by
      rw [diff_add, diff_add, diff_affine hk, add_zero]

theorem diff_virialSeq {n r i k : ℕ} {m : ℕ → ℝ} (hr : 0 < r)
    (hm : ∀ j, j ≤ n → 0 < m j) (hk : 2 ≤ k) (hik : i+k ≤ n) :
    diff k (virialSeq m) i = diff k (uRef n r) i - diff k (residual n r m) i := by
  calc
    _ = diff k (fun t => (uRef n r t - residual n r m t) + (0 + (-2 * Real.log r) * t)) i := by
      apply diff_congr
      intro t _ ht
      exact virialSeq_eq hr (ht.trans hik) (hm t (ht.trans hik))
    _ = _ := by
      rw [diff_add, diff_sub, diff_affine hk, add_zero]

end Virial.RandomMatching
