import Virial.RandomBicycleFalling

/-! Multiplicative comparisons, including zero leading weights. -/
noncomputable section
open Finset
namespace Virial.RandomMatching.Bicycle

structure Near (δ x y : ℝ) : Prop where
  nonneg : 0 ≤ y
  error : |x-y| ≤ δ*y

namespace Near

variable {x y z w a b d : ℝ}

theorem self (hx : 0 ≤ x) (hd : 0 ≤ d) : Near d x x :=
  ⟨hx,by simpa using mul_nonneg hd hx⟩

theorem mono (h : Near a x y) (ha : a ≤ b) : Near b x y :=
  ⟨h.nonneg,h.error.trans (mul_le_mul_of_nonneg_right ha h.nonneg)⟩

theorem le (h : Near a x y) : x ≤ (1+a)*y := by
  linarith only [(abs_le.mp h.error).2]

theorem ge (h : Near a x y) : (1-a)*y ≤ x := by
  linarith only [(abs_le.mp h.error).1]

theorem compose (h : Near a x y) (k : Near b y z) (ha : 0 ≤ a)
    (hd : a*(1+b)+b ≤ d) : Near d x z := by
  refine ⟨k.nonneg, (abs_sub_le x y z).trans ?_⟩
  calc
    _ ≤ a*((1+b)*z) + b*z :=
      add_le_add (h.error.trans (mul_le_mul_of_nonneg_left k.le ha)) k.error
    _ = (a*(1+b)+b)*z := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hd k.nonneg

theorem scale (h : Near a x y) (hz : 0 ≤ z) : Near a (z*x) (z*y) := by
  refine ⟨mul_nonneg hz h.nonneg, ?_⟩
  rw [← mul_sub,abs_mul,abs_of_nonneg hz,mul_left_comm a]
  exact mul_le_mul_of_nonneg_left h.error hz

theorem times (h : Near a x y) (k : Near b z w) (ha : 0 ≤ a) (hz : 0 ≤ z)
    (hd : a*(1+b)+b ≤ d) : Near d (x*z) (y*w) := by
  rw [mul_comm x]
  have p := h.scale hz
  rw [mul_comm z y] at p
  exact p.compose (k.scale h.nonneg) ha hd

theorem inverse (h : Near a x y) (hy : 0 < y) (ha : a ≤ 1/2) :
    Near (2*a) x⁻¹ y⁻¹ := by
  have hx : 0 < x := (mul_pos (by linarith : 0 < 1-a) hy).trans_le h.ge
  have ha' : 0 ≤ a := by nlinarith [h.error,abs_nonneg (x-y)]
  refine ⟨by positivity, ?_⟩
  rw [show x⁻¹-y⁻¹ = (y-x)/(x*y) by field_simp,abs_div,abs_of_pos (mul_pos hx hy),abs_sub_comm,
    div_le_iff₀ (mul_pos hx hy)]
  refine h.error.trans ?_
  rw [show 2*a*y⁻¹*(x*y) = a*(2*x) by field_simp <;> ring]
  exact mul_le_mul_of_nonneg_left (by nlinarith [h.ge]) ha'

theorem sum {ι : Type*} {S : Finset ι} {f g : ι → ℝ}
    (h : ∀ i ∈ S, Near a (f i) (g i)) :
    Near a (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  refine ⟨sum_nonneg fun i hi => (h i hi).nonneg, ?_⟩
  rw [← sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => (h i hi).error)

end Near
end Virial.RandomMatching.Bicycle
