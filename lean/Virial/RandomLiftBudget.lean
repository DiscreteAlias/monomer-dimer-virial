import Virial.RandomLiftOverlap
import Virial.RandomLiftDisjoint
import Virial.RandomLiftFirst

/-! A single exponential majorant for the finite-sample error. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift
open Estimation

variable {n r m : ℕ} {A U : ℝ} {P : Law (Pairing n r)}

structure Budget (n r m : ℕ) (A U : ℝ) : Prop where
  two : 2 ≤ U
  types : A ≤ U
  order : ((4*m:ℕ):ℝ)+1 ≤ U
  grow : base r A ^ (4*m) ≤ U
  overlap : (2:ℝ)^(12*(4*m)) ≤ U
  fits : U^8 ≤ (n:ℝ)

namespace Budget

variable (b : Budget n r m A U)
include b

theorem one : 1 ≤ U := by linarith [b.two]
theorem pos : 0 < U := by linarith [b.two]
theorem hn : 0 < n := by
  have h := b.pos
  exact_mod_cast (show 0 < (n:ℝ) from lt_of_lt_of_le (by positivity) b.fits)

theorem order_le : 4*m ≤ n := by
  exact_mod_cast (show ((4*m:ℕ):ℝ) ≤ (n:ℝ) by
    linarith [b.order,b.fits,one_mul U,show U ≤ U^8 from
      (pow_one U).symm.trans_le (pow_le_pow_right₀ b.one (by decide : 1 ≤ 8))])

theorem size_le (j : ℕ) (hj : j ≤ 4*m) : (j:ℝ) ≤ U := by
  linarith [b.order, show (j:ℝ) ≤ ((4*m:ℕ):ℝ) from Nat.cast_le.mpr hj]

theorem type_order (hA : 0 ≤ A) {j : ℕ} (hj : j ≤ 4*m) : A * (j:ℝ) ≤ n := by
  have h := b.pos
  refine le_trans (mul_le_mul b.types (b.size_le j hj) (by positivity) h.le) ?_
  rw [← sq]
  exact (pow_le_pow_right₀ b.one (by decide : 2 ≤ 8)).trans b.fits

theorem factor_le (hA : 0 ≤ A) : factor n (2*m) A * n ≤ U^3 := by
  have hn := b.hn
  have h := b.pos
  have hh := b.size_le (2*m) (by omega)
  calc
    _ = ((2*m:ℕ):ℝ) * (A * ((2*m:ℕ):ℝ)) := by unfold factor; field_simp
    _ ≤ U * (U * U) := mul_le_mul hh (mul_le_mul b.types hh (by positivity) h.le) (by positivity) h.le
    _ = _ := by ring

theorem factor_small (hA : 0 ≤ A) : factor n (2*m) A ≤ 1/2 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast b.hn
  apply le_of_mul_le_mul_right _ hn
  have h := b.pos
  have ht := mul_le_mul_of_nonneg_right b.two (by positivity : 0 ≤ U^3)
  linarith [b.factor_le hA,show U * U ^ 3 ≤ U ^ 8 by
    rw [← pow_succ']; exact pow_le_pow_right₀ b.one (by decide),b.fits]

theorem joint_le (hA : 0 ≤ A) : jointCost n r (4*m) A * n ≤ U^3 := by
  have hn := b.hn
  have h := b.pos
  have hg := one_base r hA
  calc
    _ = (((4*m:ℕ):ℝ)+1)*((2:ℝ)^(12*(4*m))*base r A^(4*m)) := by
      unfold jointCost; field_simp
    _ ≤ U*(U*U) := mul_le_mul b.order
      (mul_le_mul b.overlap b.grow (by positivity) h.le) (by positivity) h.le
    _ = _ := by ring

theorem penalty_le (hA : 0 ≤ A) : penalty n r m A * n ≤ 4*U^3 := by
  have hn := b.hn
  have h := b.pos
  have hg := one_base r hA
  have hh := b.size_le m (by omega)
  have ht := (pow_le_pow_right₀ hg (by omega : 2*m ≤ 4*m)).trans b.grow
  calc
    _ = 4*(m:ℝ)*m*base r A^(2*m) := by unfold penalty; field_simp <;> ring
    _ ≤ 4*U*U*U := by gcongr
    _ = _ := by ring

theorem first_le (hA : 0 ≤ A) (hP : Blocks P A) : first P m ≤ U^2 := by
  have h := b.pos
  have hg := one_base r hA
  have hb := hP.symmetry.image_bound b.hn hA (b.type_order hA le_rfl)
  refine (first_bound hP b.hn hA b.order_le hb (by omega : 2*m ≤ 4*m)).trans ?_
  rw [sq]
  exact mul_le_mul (b.size_le m (by omega)) b.grow (by positivity) h.le

end Budget
end Virial.RandomMatching.Inverse.Lift
