import Virial.RandomBicycleStable
import Virial.RandomBicycleFilter

/-! The centred envelope on both path parities, by scalar induction. -/
noncomputable section
namespace Virial.RandomMatching.Bicycle.Slot

theorem diff_bound (s : Seq) (hs : ∀ i, |s i| ≤ 64^i) (h : ∀ n, stencil s n = 0)
    (m : ℕ) : |diff s m| ≤ 65536 * 32^m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < 10
    · have h0 := b_bounds.1
      have h1 : |b| ≤ 64 := by rw [abs_of_pos (by linarith : 0 < b)]; exact b_bounds.2
      have he : (2:ℝ)^m ≤ 512 := by
        exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show m ≤ 9 by omega)).trans
          (by norm_num)
      unfold diff
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      refine (add_le_add (hs _) (mul_le_mul h1 (hs m) (abs_nonneg _) (by norm_num))).trans ?_
      rw [pow_succ,show (64:ℝ)^m = 2^m*32^m by rw [← mul_pow]; norm_num]
      linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (32:ℝ)^m)]
    · let n := m-10
      have he : m = n+10 := by unfold n; omega
      rw [he,stable_eq s n (h n),abs_neg]
      exact stable_bound _ _ fun i hi => ih _ (by omega)

theorem centred_bound (s : Seq) (hs : ∀ i, |s i| ≤ 64^i) (h : ∀ n, stencil s n = 0)
    (m : ℕ) : |s m| ≤ 8193 * b^m := by
  suffices |s m| + 8192 * 32^m ≤ 8193 * b^m from
    (le_add_of_nonneg_right (by positivity)).trans this
  induction m with
  | zero => have := hs 0; norm_num at this ⊢; linarith
  | succ m ih =>
    have hb := b_bounds.1
    have hb' : 0 < b := by linarith
    have hw : |s (m+1)| ≤ 65536*32^m + b*|s m| := by
      calc
        _ = |diff s m + b*s m| := by rw [diff,sub_add_cancel]
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add (diff_bound s hs h m)
          (by rw [abs_mul,abs_of_pos hb']))
    rw [pow_succ,pow_succ]
    linarith only [hw,mul_le_mul_of_nonneg_left ih hb'.le,
      mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (32:ℝ)^m)]

end Virial.RandomMatching.Bicycle.Slot
