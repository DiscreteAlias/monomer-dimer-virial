import Virial.RandomBicycleLocal
import Virial.RandomBicycleCollision

/-! Exact falling-factorial form of the mask weight. The bound below
allows rounding a population in either direction by at most one. -/
noncomputable section
namespace Virial.RandomMatching.Bicycle

variable {M m g f h k N : ℕ}

private theorem fall_mul (hu : h ≤ m) :
    m.descFactorial h * (m-h).factorial = m.factorial := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.descFactorial_succ, mul_comm (m-h), mul_assoc,
      show m-(h+1) = (m-h)-1 by omega,
      show (m-h) * (m-h-1).factorial = (m-h).factorial by
        simpa [Nat.sub_add_cancel (show 1 ≤ m-h by omega)] using
          (Nat.factorial_succ (m-h-1)).symm]
    exact ih (by omega)

private theorem choose_mul (hu : h ≤ m) :
    m.choose h * h.factorial * (m-h).factorial = m.factorial := by
  rw [mul_comm (m.choose h), ← Nat.descFactorial_eq_factorial_mul_choose]
  exact fall_mul hu

theorem mask_cross (hm : m ≤ M) (hg : g ≤ M-m) (hf : f ≤ m) :
    (M-(g+f)).choose (m-f) * M.descFactorial (g+f) =
    M.choose m * ((M-m).descFactorial g * m.descFactorial f) := by
  apply mul_right_cancel₀ (show (m-f).factorial * (M-m-g).factorial ≠ 0 from
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne')
  have hh := choose_mul (m := M-(g+f)) (h := m-f) (by omega)
  rw [show M-(g+f)-(m-f) = M-m-g by omega] at hh
  calc
    _ = M.descFactorial (g+f) * ((M-(g+f)).choose (m-f) * (m-f).factorial *
        (M-m-g).factorial) := by ring
    _ = M.factorial := by rw [hh, fall_mul (by omega)]
    _ = M.choose m * m.factorial * (M-m).factorial := (choose_mul hm).symm
    _ = M.choose m * (m.descFactorial f * (m-f).factorial) *
        ((M-m).descFactorial g * (M-m-g).factorial) := by rw [fall_mul hf, fall_mul hg]
    _ = _ := by ring

theorem chance_eq (hm : m ≤ M) (hg : g ≤ M-m) (hf : f ≤ m) (h : ℕ) :
    chance M m g f h =
      ((M-m).descFactorial g : ℝ) * m.descFactorial f /
        ((M.descFactorial (g+f) : ℝ) * m.descFactorial h) := by
  have hm' : (M.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
  have hM : (M.descFactorial (g+f) : ℝ) ≠ 0 := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    exact mul_ne_zero (by exact_mod_cast (Nat.factorial_pos _).ne')
      (by exact_mod_cast (Nat.choose_pos (show g+f ≤ M by omega)).ne')
  rw [chance, if_pos hf, ← div_div]
  congr 1
  apply (div_eq_div_iff hm' hM).mpr
  rw [mul_comm _ (M.choose m : ℝ)]
  exact_mod_cast mask_cross hm hg hf

def loss (k N : ℕ) := (k:ℝ)^2/N

theorem loss_nonneg (k N : ℕ) : 0 ≤ loss k N := by unfold loss; positivity

theorem loss_small (hn : 0 < N) (hs : 196*(k:ℝ)^2 ≤ N) :
    loss k N ≤ 1/196 := by
  rw [loss,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem fall_bound {x : ℝ} (hx : 4*(N:ℝ) ≤ x) (hx' : |(m:ℝ)-x| ≤ 1)
    (he : h ≤ 2*k) (hn : 2*k < N) (hs : 196*(k:ℝ)^2 ≤ N) :
    |(m.descFactorial h:ℝ) - x^h| ≤ 4 * loss k N * x^h := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hk : 2*(k:ℝ) < N := by exact_mod_cast hn
  have hH : (h:ℝ) ≤ 2*k := by exact_mod_cast he
  have hx0 : 0 ≤ x := by linarith
  have hu := abs_le.mp hx'
  have hy : 0 ≤ (k:ℝ)/N := by positivity
  have hy1 : (k:ℝ)/N ≤ 1 := (div_le_one hN).mpr (by linarith)
  have he' : (h:ℝ)*((k:ℝ)/N) ≤ 2 * loss k N := by
    unfold loss
    rw [← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) hN.le
  have hp := loss_nonneg k N
  have hz : (k:ℝ)/N * x ≥ 4*k := by
    have hw := mul_le_mul_of_nonneg_left hx hy
    rw [show (k:ℝ)/N*(4*N) = 4*k by field_simp] at hw
    exact hw
  rw [abs_le]
  constructor
  · have hb := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ -((k:ℝ)/N)) h
    have hf : (1 - 4*loss k N)*x^h ≤ (m.descFactorial h:ℝ) := by
      calc
        _ ≤ (1 + -((k:ℝ)/N))^h * x^h :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ (((m+1-h:ℕ):ℝ))^h := by
          rw [← mul_pow]
          apply pow_le_pow_left₀ (mul_nonneg (by linarith) hx0)
          have hmh : h ≤ m+1 := by exact_mod_cast (show (h:ℝ) ≤ m+1 by linarith)
          rw [Nat.cast_sub hmh,Nat.cast_add,Nat.cast_one]
          linarith
        _ ≤ _ := by exact_mod_cast Nat.pow_sub_le_descFactorial m h
    linarith
  · by_cases hk0 : k = 0
    · have : h = 0 := by omega
      simp [this,hk0,loss]
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hm : (m:ℝ) ≤ (1+(k:ℝ)/N)*x := by linarith
    have hb := moment_error hy h (he'.trans (by linarith [loss_small (by omega : 0 < N) hs]))
    have hf : (m.descFactorial h:ℝ) ≤ (1 + 4*loss k N)*x^h := by
      calc
        _ ≤ (m:ℝ)^h := by exact_mod_cast Nat.descFactorial_le_pow m h
        _ ≤ ((1+(k:ℝ)/N)*x)^h := pow_le_pow_left₀ (by positivity) hm h
        _ ≤ _ := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

end Virial.RandomMatching.Bicycle
