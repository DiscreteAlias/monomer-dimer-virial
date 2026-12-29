import Virial.RandomSingleCount

/-! Consecutive weights in the coefficient extraction formula. -/

noncomputable section
open PowerSeries (C X derivative)
namespace Virial.RandomMatching.Inverse

def scaledD (q : ℝ) (f : PS) := minus q * (1 + X) * derivative ℝ f

private theorem scaledD_mul (q : ℝ) (f g : PS) :
    scaledD q (f*g) = scaledD q f * g + f * scaledD q g := by
  simp only [scaledD, (derivative ℝ).leibniz, smul_eq_mul]
  ring

private theorem scaledD_inv {q : ℝ} {f a : PS} (hd : scaledD q f = a * f)
    (hu : f⁻¹ * f = 1) : scaledD q f⁻¹ = (-a) * f⁻¹ := by
  have h := scaledD_mul q f⁻¹ f
  rw [hu, hd, show scaledD q 1 = 0 by simp [scaledD]] at h
  have hn : f ≠ 0 := fun e => by simp [e] at hu
  apply mul_right_cancel₀ hn
  linear_combination -h

private theorem scaledD_pow {q : ℝ} {f a : PS} (hd : scaledD q f = a * f) (j : ℕ) :
    scaledD q (f^j) = (j * a) * (f^j) := by
  induction j with
  | zero => simp [scaledD]
  | succ j ih =>
    rw [pow_succ, scaledD_mul, ih, hd, Nat.cast_succ]
    ring

theorem scaledD_core (q : ℝ) (a v : ℕ) :
    scaledD q (core q a v) =
      C (a*q-v) * core q a v + C (q*(a+v)) * (X * core q a v) := by
  have hm : scaledD q (minus q) = (-(C q * (1 + X))) * minus q := by
    rw [scaledD, deriv_minus]
    ring
  have hp : scaledD q (1 + X) = minus q * (1 + X) := by simp [scaledD]
  rw [core, scaledD_mul, scaledD_pow (scaledD_inv hm (minus_unit q)),
    scaledD_pow (scaledD_inv hp (PowerSeries.inv_mul_cancel _ (by simp)))]
  simp only [minus, map_mul, map_sub, map_add, map_natCast]
  ring

def fwt (q : ℝ) (a v j : ℕ) := PowerSeries.coeff j (core q a v)
def lag (q : ℝ) (a v j : ℕ) := PowerSeries.coeff j (X * core q a v)

theorem lag_succ (q : ℝ) (a v j : ℕ) :
    lag q a v (j+1) = fwt q a v j := PowerSeries.coeff_succ_X_mul _ _

theorem lag_zero (q : ℝ) (a v : ℕ) : lag q a v 0 = 0 := by
  simp [lag, PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem fwt_zero (q : ℝ) (a v : ℕ) : fwt q a v 0 = 1 := by
  simp [fwt, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    core, minus, PowerSeries.constantCoeff_inv]

theorem core_step (q : ℝ) (a v j : ℕ) :
    (j+1 : ℝ) * fwt q a v (j+1) =
      (a*q-v+(q-1)*j) * fwt q a v j + q*(a+v+j-1) * lag q a v j := by
  let F := core q a v
  let T := derivative ℝ F
  have hx (i : ℕ) : PowerSeries.coeff i (X * T) = (i:ℝ) * fwt q a v i := by
    cases i with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    | succ i =>
      rw [PowerSeries.coeff_succ_X_mul]
      simp only [T, F, PowerSeries.coeff_derivative, fwt, Nat.cast_succ]
      ring
  have hxx : PowerSeries.coeff j (X * (X * T)) = ((j:ℝ)-1) * lag q a v j := by
    cases j with
    | zero => simp [lag_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    | succ j =>
      rw [PowerSeries.coeff_succ_X_mul, lag_succ, hx, Nat.cast_succ]
      ring
  have h := congrArg (PowerSeries.coeff j) (scaledD_core q a v)
  have e : scaledD q F = T - C (q-1) * (X * T) - C q * (X * (X * T)) := by
    simp only [scaledD, minus, T, map_sub, map_one]
    ring
  rw [e, map_sub, map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hxx, hx] at h
  unfold T F at h
  rw [PowerSeries.coeff_derivative] at h
  unfold fwt lag at *
  push_cast at h
  linear_combination h

theorem fwt_grow {q A : ℝ} {a v : ℕ} (hq : 1 ≤ q) (ha : 1 ≤ a)
    (hA : 0 < A) (he : A ≤ a*q-v) (j : ℕ) :
    0 < fwt q a v j ∧ 0 ≤ lag q a v j ∧ A * lag q a v j ≤ j * fwt q a v j := by
  induction j with
  | zero => simp [fwt_zero, lag_zero]
  | succ j ih =>
    obtain ⟨hf,hl,_⟩ := ih
    have h₁ : A ≤ a*q-v+(q-1)*j :=
      he.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hq) (Nat.cast_nonneg _)))
    have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
    have h₂ : 0 ≤ q*(a+v+j-1) :=
      mul_nonneg (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) v, Nat.cast_nonneg (α := ℝ) j])
    have ht : A * fwt q a v j ≤ (j+1 : ℝ) * fwt q a v (j+1) := by
      rw [core_step]
      exact (mul_le_mul_of_nonneg_right h₁ hf.le).trans (le_add_of_nonneg_right (mul_nonneg h₂ hl))
    rw [lag_succ, Nat.cast_succ]
    exact ⟨pos_of_mul_pos_right ((mul_pos hA hf).trans_le ht) (by positivity), hf.le, ht⟩

def combined (q : ℝ) (a v j : ℕ) := fwt q a v j + q * lag q a v j

theorem weight_eq (n r k j : ℕ) : weight n r k j =
    combined ((r:ℝ)-1) (2*(n-k)+1) ((r-2)*n) j := by
  unfold weight extractor plus combined fwt lag
  rw [add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul]

theorem combined_step {q A : ℝ} {a v : ℕ} (hq : 1 ≤ q) (ha : 1 ≤ a)
    (hA : 0 < A) (he : A ≤ a*q-v) (j : ℕ) :
    0 < combined q a v j ∧
    A * combined q a v j ≤ (j+1:ℝ) * combined q a v (j+1) ∧
    (j+1:ℝ) * combined q a v (j+1) ≤
      (q*(a+2*j+1) + (a+v+j)) * combined q a v j := by
  obtain ⟨hf,hl,hc⟩ := fwt_grow hq ha hA he j
  have hn : 0 ≤ q := by linarith
  have hm := (fwt_grow hq ha hA he (j+1)).2.2
  rw [lag_succ, Nat.cast_succ] at hm
  unfold combined
  rw [lag_succ]
  refine ⟨add_pos_of_pos_of_nonneg hf (mul_nonneg hn hl), ?_, ?_⟩
  · nlinarith only [hm, mul_le_mul_of_nonneg_left hc hn, mul_nonneg hn hf.le]
  · have h1 : 0 ≤ ((a:ℝ)+2*v+2*j) * fwt q a v j :=
      mul_nonneg (by positivity) hf.le
    have h2 : 0 ≤ (q*(a+2*j+1)+1) * (q * lag q a v j) :=
      mul_nonneg (by positivity) (mul_nonneg hn hl)
    linear_combination core_step q a v j + h1 + h2

def gap (n r k : ℕ) : ℝ := r * (n:ℝ) - 2 * (r-1:ℝ) * k

theorem weight_step {n r k : ℕ} (hr : 3 ≤ r) (hk : k ≤ n) (hg : 0 < gap n r k)
    (j : ℕ) :
    0 < weight n r k j ∧
    gap n r k * weight n r k j ≤ (j+1:ℝ) * weight n r k (j+1) ∧
    (j+1:ℝ) * weight n r k (j+1) ≤
      (((r:ℝ)-1)*(2*(n-k:ℝ)+1+2*j+1) +
        (2*(n-k:ℝ)+1+((r:ℝ)-2)*n+j))*weight n r k j := by
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have ev : gap n r k ≤ ((2*(n-k)+1 : ℕ) : ℝ) * ((r:ℝ)-1) - (((r-2)*n : ℕ) : ℝ) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
      Nat.cast_sub hk, Nat.cast_sub (by omega : 2 ≤ r)]
    unfold gap
    nlinarith
  have h := combined_step (by linarith : 1 ≤ (r:ℝ)-1) (by omega : 1 ≤ 2*(n-k)+1) hg ev j
  simp only [weight_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
      Nat.cast_sub hk, Nat.cast_sub (by omega : 2 ≤ r)] at h ⊢
  exact h

end Virial.RandomMatching.Inverse
