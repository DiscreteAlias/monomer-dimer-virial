import Virial.RandomBicycleUnsigned
import Virial.RandomBicyclePoly
import Virial.RandomBicycleReweight

/-! All absolute costs in the variance have a common polynomial budget. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Bicycle.Explore
open Inverse.Lift Inverse.Estimation Inverse.Bass

variable {N t : ℕ} {F : Base 9}

def extra (t : ℕ) := 2*((2*t:ℕ):ℝ)^2

def residue (t : ℕ) :=
  ((1+tariff t) * (budget 1 t + budget 3 (2*t)) +
    (3 * tariff t + (t:ℝ)^2) * (budget 1 t)^2 +
      (tariff t + extra t) * budget 2 (2*t)) * polyWeight t ^ 2

theorem budget_poly {f : ℕ → ℕ} (r : ℕ) (hf : Poly fun t => (f t:ℝ)) :
    Poly fun t => budget r (f t) := by
  unfold budget denom
  exact ((Poly.const (by positivity)).mul
    (((Poly.const (by norm_num)).mul hf).add (Poly.const (by norm_num)))).mul
    (((Poly.const (by positivity)).mul ((hf.add (Poly.const zero_le_one)).pow 4)).pow (r+1))

theorem residue_poly : Poly residue := by
  have h2 : Poly (fun t => ((2*t:ℕ):ℝ)) := by
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    exact (Poly.const (by norm_num)).mul Poly.id
  have ht : Poly tariff := (Poly.const zero_le_one).add
    ((Poly.const (by norm_num)).mul (h2.pow 2))
  have hx : Poly extra := (Poly.const (by norm_num)).mul (h2.pow 2)
  have hw : Poly polyWeight := (Poly.const (by positivity)).mul
    ((Poly.id.add (Poly.const zero_le_one)).pow 3)
  have h1 := budget_poly (f := id) 1 Poly.id
  have h3 := budget_poly (f := fun i => 2*i) 3 h2
  have h4 := budget_poly (f := fun i => 2*i) 2 h2
  exact (((((Poly.const zero_le_one).add ht).mul (h1.add h3)).add
    ((((Poly.const (by norm_num)).mul ht).add (Poly.id.pow 2)).mul
      (h1.pow 2))).add ((ht.add hx).mul h4)).mul (hw.pow 2)

theorem price_compare {x y z a b c d e w m : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hw : 0 ≤ w) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hm : 0 ≤ m) (hn : 1 ≤ m)
    (hs : x ≤ a*w/m) (ht : y ≤ b*w^2/m^3) (hu : z ≤ c*w^2/m^2) (t : ℝ) :
    (1+d/m)*(x+y) + ((3*d + t^2)/m)*x^2 + d/m*z + e/m*z ≤
    ((1+d)*(a+b) + (3*d+t^2)*a^2 + (d+e)*c) * (w/m + w^2/m^3) := by
  have hm' : 0 < m := lt_of_lt_of_le zero_lt_one hn
  have h1 := mul_le_mul (add_le_add le_rfl (div_le_self hd hn)) (add_le_add hs ht)
    (add_nonneg hx hy) (by positivity : 0 ≤ 1+d)
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hs 2)
    (show 0 ≤ (3*d+t^2)/m by positivity)
  have h3 := mul_le_mul_of_nonneg_left hu (show 0 ≤ d/m by positivity)
  have h4 := mul_le_mul_of_nonneg_left hu (show 0 ≤ e/m by positivity)
  refine (add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans ?_
  simp only [div_eq_mul_inv,← inv_pow]
  have hv : 0 ≤ m⁻¹ := by positivity
  linarith only [show 0 ≤ (1+d)*a*w^2*(m⁻¹)^3 by positivity,
    show 0 ≤ ((1+d)*b+(3*d+t^2)*a^2+(d+e)*c)*w*m⁻¹ by positivity]

end Virial.RandomMatching.Bicycle.Explore
