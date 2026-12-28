import Virial.RandomLoopLimit

/-!
# The inverse of the limiting occupancy series

Double-row counts identify the even coefficients with scaled central
binomial coefficients. Their recurrence implies (1 - q² X²) D² = 1.
After dividing by q to the degree, the inverse coefficients past the
constant term are nonpositive differences, and their absolute sum telescopes.
-/

noncomputable section
open Finset Filter Topology
open PowerSeries (C X constantCoeff derivative)

namespace Virial.RandomMatching

open Occupancy
variable {r : ℕ}

private lemma occ_double_ratio (hr : 3 ≤ r) (e : ℕ) :
    Tendsto (fun n : ℕ => ((doubleSets n r e).card : ℝ)^2 / ((n*r).choose e : ℝ))
      atTop (𝓝 (occSeries r e)) := by
  obtain ⟨x, _, he, hd⟩ := occupancy_limits hr e
  have hx : x = occSeries r e := tendsto_nhds_unique he (occSeries_limit hr e)
  rw [hx] at hd
  simpa only [pairAvg_doublePairs] using hd

theorem occSeries_odd (hr : 3 ≤ r) (a : ℕ) : occSeries r (2*a+1) = 0 := by
  have h := occ_double_ratio hr (2*a+1)
  simp only [card_doubleSets_odd, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_div] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem occSeries_even (hr : 3 ≤ r) (a : ℕ) :
    occSeries r (2*a) = ((2*a).choose a : ℝ) / 2^(2*a) * ((r : ℝ)-1)^(2*a) := by
  have hr₀ : 0 < r := by omega
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr₀
  have hf : 0 < ((2*a).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [← evenValue_eq hr₀ a]
  refine tendsto_nhds_unique (occ_double_ratio hr (2*a)) ?_
  have h : Tendsto (fun n : ℕ => ((doubleSets n r (2*a)).card : ℝ)^2 / (n : ℝ)^(2*a))
      atTop (𝓝 ((leading r a)^2)) := by
    simpa only [div_pow, ← pow_mul, Nat.mul_comm a 2] using (double_limit r a).pow 2
  unfold evenValue
  refine (h.div (choose_limit hr₀ (2*a)) (by positivity)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  change ((doubleSets n r (2*a)).card : ℝ)^2 / (n : ℝ)^(2*a) /
    (((n*r).choose (2*a) : ℝ) / (n : ℝ)^(2*a)) = _
  rw [div_div_eq_mul_div, div_mul_cancel₀ _ (by positivity)]

theorem occSeries_nonneg (hr : 3 ≤ r) (j : ℕ) : 0 ≤ occSeries r j :=
  le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := (0 : ℝ))) (occ_double_ratio hr j)
    (fun _ => by positivity)

private lemma occ_binomial_step (a : ℕ) :
    ((2*(a+1)).choose (a+1) : ℝ) / 2^(2*(a+1)) * (2*(a : ℝ)+2) =
      ((2*a).choose a : ℝ) / 2^(2*a) * (2*(a : ℝ)+1) := by
  have hnat : (a+1) * (2*(a+1)).choose (a+1) = 2 * (2*a+1) * (2*a).choose a :=
    Nat.succ_mul_centralBinom_succ a
  have hc : ((a : ℝ)+1) * ((2*(a+1)).choose (a+1) : ℝ) =
      2 * (2*(a : ℝ)+1) * ((2*a).choose a : ℝ) := by exact_mod_cast hnat
  have hd : (2 : ℝ)^(2*(a+1)) = (2 : ℝ)^(2*a) * 4 := by
    rw [show 2*(a+1) = 2*a + 2 by omega, pow_add]
    norm_num
  rw [hd, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination 2 * (2 : ℝ)^(2*a) * hc

/-- One recurrence covers both parities, including the zero coefficient. -/
theorem occSeries_step (hr : 3 ≤ r) (k : ℕ) :
    occSeries r (k+2) * ((k : ℝ)+2) =
      ((r : ℝ)-1)^2 * occSeries r k * ((k : ℝ)+1) := by
  by_cases hk : k = 2*(k/2)
  · obtain ⟨a, rfl⟩ : ∃ a, k = 2*a := ⟨k/2, hk⟩
    have hq : ((r : ℝ)-1)^(2*(a+1)) = ((r : ℝ)-1)^(2*a) * ((r : ℝ)-1)^2 := by
      rw [show 2*(a+1) = 2*a + 2 by omega, pow_add]
    rw [show 2*a+2 = 2*(a+1) by omega, occSeries_even hr (a+1), occSeries_even hr a, hq,
      Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ = (((2*(a+1)).choose (a+1) : ℝ) / 2^(2*(a+1)) * (2*(a : ℝ)+2)) *
          (((r : ℝ)-1)^(2*a) * ((r : ℝ)-1)^2) := by ring
      _ = _ := by rw [occ_binomial_step]; ring
  · obtain ⟨a, rfl⟩ : ∃ a, k = 2*a+1 := ⟨k/2, by omega⟩
    rw [show 2*a+1+2 = 2*(a+1)+1 by omega, occSeries_odd hr (a+1), occSeries_odd hr a]
    ring

private lemma occSeries_step_le (hr : 3 ≤ r) (k : ℕ) :
    occSeries r (k+2) ≤ ((r : ℝ)-1)^2 * occSeries r k := by
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (k : ℝ)+1)).mp
  nlinarith only [occSeries_step hr k, occSeries_nonneg hr (k+2)]

private lemma occ_coeff_euler (D : PowerSeries ℝ) (k : ℕ) :
    PowerSeries.coeff k (X * derivative ℝ D) = PowerSeries.coeff k D * (k : ℝ) := by
  cases k with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, Nat.cast_succ]

theorem occSeries_differential (hr : 3 ≤ r) :
    (1 - C (((r : ℝ)-1)^2) * X^2) * derivative ℝ (PowerSeries.mk (occSeries r)) =
      C (((r : ℝ)-1)^2) * X * PowerSeries.mk (occSeries r) := by
  rw [sub_mul, one_mul, mul_assoc, mul_assoc, pow_two (X : PowerSeries ℝ), mul_assoc X X]
  apply PowerSeries.ext
  intro j
  rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  cases j with
  | zero =>
    have h₁ : occSeries r 1 = 0 := occSeries_odd hr 0
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, h₁]
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, occ_coeff_euler,
      PowerSeries.coeff_derivative]
    simp only [PowerSeries.coeff_mk, Nat.cast_succ]
    linear_combination occSeries_step hr k

private lemma occ_inv_of_differential {q : ℝ} {D : PowerSeries ℝ}
    (hc : constantCoeff D = 1)
    (he : (1 - C (q^2) * X^2) * derivative ℝ D = C (q^2) * X * D) :
    D⁻¹ = (1 - C (q^2) * X^2) * D := by
  have hd : derivative ℝ ((1 - C (q^2) * X^2) * D * D) = 0 := by
    simp only [pow_two (X : PowerSeries ℝ), (derivative ℝ).leibniz, map_sub (derivative ℝ),
      (derivative ℝ).map_one_eq_zero, PowerSeries.derivative_C, PowerSeries.derivative_X, smul_eq_mul]
    linear_combination 2 * D * he
  have hprod : (1 - C (q^2) * X^2) * D * D = 1 := by
    apply PowerSeries.ext
    intro j
    cases j with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hc]
    | succ j =>
      have hj := congrArg (PowerSeries.coeff j) hd
      rw [PowerSeries.coeff_derivative, map_zero] at hj
      have hz := (mul_eq_zero.mp hj).resolve_right (by positivity)
      rw [hz]
      simp [PowerSeries.coeff_one]
  have hn : D ≠ 0 := by intro h; simp [h] at hc
  apply mul_right_cancel₀ hn
  rw [PowerSeries.inv_mul_cancel D (by rw [hc]; norm_num), hprod]

theorem occ_inverse_identity (hr : 3 ≤ r) :
    (PowerSeries.mk (occSeries r))⁻¹ =
      (1 - C (((r : ℝ)-1)^2) * X^2) * PowerSeries.mk (occSeries r) :=
  occ_inv_of_differential (q := (r : ℝ)-1)
    (by rw [PowerSeries.constantCoeff_mk, occSeries_zero hr]) (occSeries_differential hr)

private lemma occ_inverse_low (hr : 3 ≤ r) {j : ℕ} (hj : j < 2) :
    PowerSeries.coeff j ((PowerSeries.mk (occSeries r))⁻¹) = occSeries r j := by
  rw [occ_inverse_identity hr, sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_mk,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_neg (by omega), mul_zero, sub_zero]

theorem occ_inverse_step (hr : 3 ≤ r) (k : ℕ) :
    PowerSeries.coeff (k+2) ((PowerSeries.mk (occSeries r))⁻¹) =
      occSeries r (k+2) - ((r : ℝ)-1)^2 * occSeries r k := by
  rw [occ_inverse_identity hr, sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_mk,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_pos (by omega),
    Nat.add_sub_cancel, PowerSeries.coeff_mk]

/-- Exact absolute mass through degree k+1. Both boundary terms are nonnegative. -/
theorem occ_inverse_mass_succ (hr : 3 ≤ r) (k : ℕ) :
    (∑ j ∈ range (k+2), |PowerSeries.coeff j ((PowerSeries.mk (occSeries r))⁻¹)| /
      ((r : ℝ)-1)^j) =
      2 - occSeries r k / ((r : ℝ)-1)^k - occSeries r (k+1) / ((r : ℝ)-1)^(k+1) := by
  induction k with
  | zero =>
    have h₁ : occSeries r 1 = 0 := occSeries_odd hr 0
    rw [sum_range_succ, sum_range_one, occ_inverse_low hr (by decide : 0 < 2),
      occ_inverse_low hr (by decide : 1 < 2), occSeries_zero hr, h₁]
    norm_num
  | succ k ih =>
    have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
    have hq : (0 : ℝ) < (r : ℝ)-1 := by linarith
    have hcancel : ((r : ℝ)-1)^2 * occSeries r k / ((r : ℝ)-1)^(k+2) =
        occSeries r k / ((r : ℝ)-1)^k := by
      rw [pow_add]
      field_simp <;> ring
    rw [sum_range_succ, ih, occ_inverse_step hr k, abs_of_nonpos (sub_nonpos.mpr
      (occSeries_step_le hr k)), neg_sub, sub_div, hcancel]
    ring

theorem occ_inverse_mass (hr : 3 ≤ r) (m : ℕ) :
    (∑ j ∈ range (m+1), |PowerSeries.coeff j ((PowerSeries.mk (occSeries r))⁻¹)| /
      ((r : ℝ)-1)^j) ≤ 2 := by
  cases m with
  | zero =>
    rw [sum_range_one, occ_inverse_low hr (by decide : 0 < 2), occSeries_zero hr]
    norm_num
  | succ m =>
    rw [occ_inverse_mass_succ hr m]
    have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
    have hq : (0 : ℝ) < (r : ℝ)-1 := by linarith
    have ha := div_nonneg (occSeries_nonneg hr m) (pow_nonneg hq.le m)
    have hb := div_nonneg (occSeries_nonneg hr (m+1)) (pow_nonneg hq.le (m+1))
    linarith

end Virial.RandomMatching
