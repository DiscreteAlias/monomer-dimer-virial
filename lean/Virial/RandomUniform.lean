import Virial.RandomCore

/-!
Simultaneous bounds for the entire triangle of finite differences.
The cutoff is independent of the size, the initial index and the random sample.
-/

noncomputable section
open Filter Topology

namespace Virial.RandomMatching

private theorem desc_half {n k : ℕ} (hk : 2*k ≤ n) :
    ((n : ℝ)/2)^k ≤ n.descFactorial k := by
  have h : n ≤ 2 * (n + 1 - k) := by omega
  have e : (n : ℝ) ≤ 2 * ((n + 1 - k : ℕ) : ℝ) := by exact_mod_cast h
  calc
    _ ≤ ((n + 1 - k : ℕ) : ℝ)^k := by gcongr; linarith
    _ ≤ _ := by exact_mod_cast Nat.pow_sub_le_descFactorial n k

private theorem small_orders {R M ε : ℝ} (hR : 1 < R) (hM : 0 ≤ M)
    (he : 0 < ε) {r : ℕ} (hr : 2 ≤ r) (k : ℕ) (hk : 2 ≤ k) :
    ∀ᶠ n : ℕ in atTop,
      ((k.factorial : ℝ) / (R-1)^k) * M / (n.descFactorial k : ℝ) <
        ε * (((k-2).factorial : ℝ) / ((r : ℝ) * n)^(k-1)) := by
  let A := ((k.factorial : ℝ) / (R-1)^k) * M
  let C := A * 2^k * (r : ℝ)^(k-1)
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  filter_upwards [eventually_ge_atTop (2*k), eventually_ge_atTop N] with n hn hNn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hA : 0 ≤ A := by unfold A; have := sub_pos.mpr hR; positivity
  have hs : C < ε * n := by
    rw [mul_comm ε]
    exact (div_lt_iff₀ he).mp (hN.trans_le (by exact_mod_cast hNn))
  have hp : (n : ℝ)^k = (n : ℝ)^(k-1) * n := by
    conv => lhs; rw [show k = k-1+1 by omega, pow_succ]
  have hpos : 0 < ((r : ℝ)*n)^(k-1) := by positivity
  have hf : (1 : ℝ) ≤ (k-2).factorial := by
    exact_mod_cast (show 1 ≤ (k-2).factorial from Nat.factorial_pos (k-2))
  calc
    _ ≤ A / ((n : ℝ)/2)^k :=
      div_le_div_of_nonneg_left hA (by positivity) (desc_half hn)
    _ < ε * (1 / ((r : ℝ) * n)^(k-1)) := by
      rw [div_pow, div_div_eq_mul_div, ← mul_div_assoc, mul_one,
        div_lt_div_iff₀ (by positivity) hpos, mul_pow, hp]
      unfold C at hs
      nlinarith only [mul_lt_mul_of_pos_right hs (show 0 < (n : ℝ)^(k-1) by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hf hpos.le) he.le

/-- Uniform all-orders implication for two complementary bounds on the error.
The input in the first range uses the factorial scale. In the second it uses
the actual distance to the endpoint, even when the last size is n. -/
theorem uniform_triangle {R M ε : ℝ} (hR : 1 < R) (hM : 0 ≤ M)
    (he : 0 < ε) {r : ℕ} (hr : 2 ≤ r) :
    ∀ᶠ n : ℕ in atTop, ∀ i k : ℕ, 2 ≤ k → i+k ≤ n →
      ∀ x b : ℝ,
        x ≤ ((k.factorial : ℝ) / (R-1)^k) * M / (n.descFactorial k : ℝ) →
        ((n-i).choose k : ℝ) * x ≤ M / R^k →
        ((k-2).factorial : ℝ) / ((r : ℝ) * n)^(k-1) ≤ b →
        1 / (2 * (k : ℝ)^2 * ((n-i).choose k : ℝ)) ≤ b →
        x < ε * b := by
  have ht : Tendsto (fun k : ℕ => (k : ℝ)^2 / R^k * (2*M)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_const_div_const_pow_of_one_lt 2 hR).mul_const (2*M)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds he))
  have hsmall : ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.range K, 2 ≤ k →
      ((k.factorial : ℝ) / (R-1)^k) * M / (n.descFactorial k : ℝ) <
        ε * (((k-2).factorial : ℝ) / ((r : ℝ)*n)^(k-1)) := by
    apply (Finset.eventually_all _).2
    intro k _
    by_cases hk : 2 ≤ k
    · exact (small_orders hR hM he hr k hk).mono (fun _ h _ => h)
    · exact Eventually.of_forall fun _ h => (hk h).elim
  filter_upwards [hsmall] with n hn
  intro i k hk hik x b hx hy hb hc
  by_cases h : k < K
  · exact (hx.trans_lt (hn k (Finset.mem_range.mpr h) hk)).trans_le
      (mul_le_mul_of_nonneg_left hb he.le)
  have hbin : (0 : ℝ) < (n-i).choose k :=
    by exact_mod_cast Nat.choose_pos (show k ≤ n-i by omega)
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have ht' : 0 < 2 * (k : ℝ)^2 := by positivity
  have hlarge : x * (2 * (k : ℝ)^2 * ((n-i).choose k : ℝ)) < ε := by
    calc
      _ = ((n-i).choose k : ℝ) * x * (2 * (k : ℝ)^2) := by ring
      _ ≤ M / R^k * (2 * (k : ℝ)^2) := mul_le_mul_of_nonneg_right hy ht'.le
      _ = (k : ℝ)^2 / R^k * (2*M) := by ring
      _ < ε := hK k (le_of_not_gt h)
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hc he.le)
  rw [← mul_div_assoc, mul_one]
  exact (lt_div_iff₀ (mul_pos ht' hbin)).mpr hlarge

/-- Nonnegativity at orders zero and one follows from the second differences and
the two initial normalizations. -/
theorem graph_lower_orders {n : ℕ} {f : ℕ → ℝ} (h0 : f 0 = 0) (h1 : f 1 = 0)
    (h : ∀ i k : ℕ, 2 ≤ k → i+k ≤ n → 0 < diff k f i) :
    ∀ i k : ℕ, i+k ≤ n → 0 ≤ diff k f i := by
  have hone : ∀ t : ℕ, t + 1 ≤ n → 0 ≤ diff 1 f t := by
    intro t ht
    induction t with
    | zero => simp [diff_one, h0, h1]
    | succ t ih =>
      have H := h t 2 le_rfl (by omega)
      exact (ih (by omega)).trans (sub_pos.mp H).le
  have hzero : ∀ t : ℕ, t ≤ n → 0 ≤ f t := by
    intro t ht
    induction t with
    | zero => exact h0.ge
    | succ t ih =>
      have H := hone t ht
      rw [diff_one] at H
      exact (ih (by omega)).trans (sub_nonneg.mp H)
  intro i k hik
  match k with
  | 0 => exact hzero i hik
  | 1 => exact hone i hik
  | k+2 => exact (h i _ (by omega) hik).le

end Virial.RandomMatching
