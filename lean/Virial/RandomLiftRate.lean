import Virial.RandomLiftCensus

/-! Removing sampling without replacement from the first moment. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift
open Estimation

theorem power_loss {N k : ℕ} (hn : k ≤ N) :
    (1 - (k:ℝ)^2 / N) * (N:ℝ)^k ≤ ((N:ℝ)-k)^k := by
  by_cases hz : N = 0
  · have hk : k = 0 := by omega
    simp [hk]
  have hp : 0 < (N:ℝ) := by positivity
  have hh : -1 ≤ -((k:ℝ)/N) := by
    rw [neg_le_neg_iff,div_le_iff₀ hp,one_mul]
    exact_mod_cast hn
  have ht := one_add_mul_le_pow (by linarith : -2 ≤ -((k:ℝ)/N)) k
  have he : 1 - (k:ℝ)^2 / N = 1 + k * (-((k:ℝ)/N)) := by ring
  rw [he]
  refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (N:ℝ)^k)).trans_eq ?_
  rw [← mul_pow]
  congr 1
  field_simp
  <;> ring


theorem relative_error {a b t : ℝ} (ht : 0 ≤ t) (hs : t ≤ 1/2) (hb : 0 ≤ b)
    (hl : (1-t)*b ≤ a) (hu : (1-t)*a ≤ b) : |b-a| ≤ 2*t*b := by
  rw [abs_le]
  have he : a ≤ (1+2*t)*b := by
    apply le_of_mul_le_mul_left _ (show 0 < 1-t by linarith)
    rw [← mul_assoc (1-t)]
    exact hu.trans (le_mul_of_one_le_left hb (by nlinarith))
  constructor <;> linarith [mul_nonneg ht hb]


variable {n r N k D : ℕ} {P : Law (Pairing n r)} {u v : Stub n r → Fin D}
  {W : Type} {T : Finset W}

theorem mean_error (C : Census u v N k T) (h : Uniform P u v N)
    (hk : 0 < k) (hn : k ≤ N) (hs : (k:ℝ)^2 / N ≤ 1/2) :
    |(T.card:ℝ)/(2*k) - expectation P (fun p => circuitCount p k)| ≤
    2 * ((k:ℝ)^2 / N) * T.card := by
  have hp : 0 < N := hk.trans_le hn
  have hd : 1 ≤ 2*(k:ℝ) := by linarith [show (1:ℝ) ≤ k by exact_mod_cast hk]
  obtain ⟨hl,hu⟩ := C.sandwich h hn
  let E := expectation P (fun p => circuitCount p k)
  have he : 0 ≤ 2 * k * E := by
    have h₀ : 0 ≤ E := sum_nonneg fun p _ => mul_nonneg (P.nonneg p) (Nat.cast_nonneg _)
    positivity
  have hr : |(T.card:ℝ) - 2*k*E| ≤ 2 * ((k:ℝ)^2/N) * T.card := by
    refine relative_error (by positivity) hs (Nat.cast_nonneg _) ?_ ?_
    · apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ)^k)
      rw [← mul_assoc,mul_comm ((N:ℝ)^k)]
      exact (mul_le_mul_of_nonneg_right (power_loss hn) (Nat.cast_nonneg _)).trans hl
    · apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ)^k)
      rw [← mul_assoc,mul_comm ((N:ℝ)^k)]
      exact (mul_le_mul_of_nonneg_right (power_loss hn) he).trans hu
  refine le_trans (le_mul_of_one_le_left (abs_nonneg _) hd) ?_
  conv_lhs => lhs; rw [← abs_of_pos (show 0 < 2*(k:ℝ) by positivity)]
  rw [← abs_mul,mul_sub,
    mul_div_cancel₀ _ (show (2:ℝ)*k ≠ 0 by positivity)]
  exact hr

end Virial.RandomMatching.Inverse.Lift
