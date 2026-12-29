import Virial.RandomSingleCount

/-!
# Finite differences on free path lengths in degree nine

A path has a constant mode, with ratio 64 on either parity, and a
centred remainder. Repeating a cycle can dilate the length by any
positive integer. The bound below retains geometric decay in that
integer. All coefficients are formal. No convergence at a pole is used.
-/
noncomputable section
open Finset
open PowerSeries (C X)
namespace Virial.RandomMatching.Bicycle

abbrev Series := PowerSeries ℝ
abbrev term (n : ℕ) := PowerSeries.coeff (R := ℝ) n

def diff : Series := 1 - C 64 * X^2

/-- The argument charges the original length plus a copies of that length. -/
def stretch (K : ℕ → ℝ) (a : ℕ) : Series :=
  PowerSeries.mk fun n => if (a+1) ∣ n then K (n/(a+1)) else 0

theorem stretch_zero (K : ℕ → ℝ) (n : ℕ) : term n (stretch K 0) = K n := by
  simp [term,stretch]

theorem diff_term (f : Series) (n : ℕ) :
    term n (diff * f) = term n f - 64 * (if 2 ≤ n then term (n-2) f else 0) := by
  rw [diff,sub_mul,one_mul,mul_assoc,map_sub]
  simp only [term,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul']

structure PathBound (r B : ℝ) (K : ℕ → ℝ) : Prop where
  nonneg : 0 ≤ B
  zero : K 0 = 0
  raw : ∀ j, |K j| ≤ B * 8^j
  centred : ∃ U : ℕ → ℝ, (∀ j, U (j+3) = 64 * U (j+1)) ∧
    ∀ j, |K j - U j| ≤ B * r^j

variable {r B : ℝ} {K : ℕ → ℝ}

/-- A repeated segment already has a smaller exponential rate before filtering. -/
theorem dilated (hr : 6 ≤ r) (h : PathBound r B K) {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    |term n (stretch K a)| ≤ B * (1/2:ℝ)^a * r^n := by
  have hB := h.nonneg
  have hr0 : 0 ≤ r := by linarith
  rw [term,stretch,PowerSeries.coeff_mk]
  split
  · next hd =>
    let j := n/(a+1)
    have he : (a+1)*j = n := Nat.mul_div_cancel' hd
    by_cases hj : j = 0
    · change |K j| ≤ _
      rw [hj,h.zero,abs_zero]
      positivity
    have hl : 2*j ≤ n := by
      rw [← he]
      exact Nat.mul_le_mul_right _ (by omega)
    have hle : a ≤ n := by
      have hx := Nat.mul_le_mul_left (a+1) (show 1 ≤ j by omega)
      omega
    refine (h.raw j).trans ?_
    calc
      B * 8^j ≤ B * ((3:ℝ)^2)^j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) hB
      _ ≤ B * 3^n := by
        rw [← pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hl) hB
      _ = B * (1/2:ℝ)^n * 6^n := by
        rw [mul_assoc,← mul_pow]
        norm_num
      _ ≤ _ := by
        apply mul_le_mul _ (pow_le_pow_left₀ (by norm_num) hr _) (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle) hB
  · rw [abs_zero]
    positivity

private theorem two_terms {x y D : ℝ} (hr : 1 ≤ r) (hd : 0 ≤ D) {i n : ℕ} (hi : i ≤ n)
    (hx : |x| ≤ D * r^n) (hy : |y| ≤ D * r^i) :
    |x - 64*y| ≤ 65 * D * r^n := by
  have hb := hy.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hi) hd)
  rw [abs_le] at hx hb ⊢
  constructor <;> linarith

theorem path_difference (hr : 6 ≤ r) (h : PathBound r B K) (a n : ℕ) :
    |term n (diff * stretch K a)| ≤ 65 * B * (1/2:ℝ)^a * r^n := by
  have hB := h.nonneg
  have h1 : 1 ≤ r := by linarith
  have hr0 : 0 ≤ r := by linarith
  rw [diff_term]
  by_cases ha : a = 0
  · subst a
    simp only [stretch_zero, pow_zero, mul_one]
    by_cases hn : 3 ≤ n
    · obtain ⟨U,hU,hK⟩ := h.centred
      have he : U n = 64 * U (n-2) := by
        have hu := hU (n-3)
        rwa [show n-3+3=n by omega,show n-3+1=n-2 by omega] at hu
      rw [if_pos (show 2 ≤ n by omega),show K n - 64 * K (n-2) =
          (K n - U n) - 64 * (K (n-2) - U (n-2)) by rw [he]; ring]
      exact two_terms h1 hB (Nat.sub_le n 2) (hK _) (hK _)
    · have hx : |K n| ≤ B * 64 := by
        refine (h.raw n).trans (mul_le_mul_of_nonneg_left ?_ hB)
        exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8)
          (show n ≤ 2 by omega)).trans (by norm_num)
      have hy : (if 2 ≤ n then K (n-2) else 0) = 0 := by
        split
        · rw [show n-2 = 0 by omega,h.zero]
        · rfl
      rw [hy,mul_zero,sub_zero]
      exact hx.trans ((show B * 64 ≤ 65 * B by linarith).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)))
  · rw [mul_assoc (65:ℝ) B]
    apply two_terms h1 (by positivity) (Nat.sub_le n 2) (dilated hr h (by omega) n)
    split
    · exact dilated hr h (by omega) _
    · rw [abs_zero]
      positivity

end Virial.RandomMatching.Bicycle
