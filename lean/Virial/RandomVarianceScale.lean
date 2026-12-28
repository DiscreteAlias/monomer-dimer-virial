import Virial.RandomBinomialWeights
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Asymptotic variance of the linear Poisson sum

The coefficient of degree k in a product of two binomial polynomials
gives a positive mixture of central binomial ratios. The mixture admits
elementary bounds using the first and translated inverse moments.
A squared recurrence then separates even lengths and controls the cost
of excluding parallel edges. The final limit is for the linear term.
-/

noncomputable section
namespace Virial.RandomMatching.Profile

/-!
## Binomial collision probabilities and the central binomial ratio
-/

section
open Finset

def collision (r k : ℕ) : ℝ :=
  ∑ j ∈ range (k+1), binomialMass r k j ^ 2

def mix (p : ℝ) (k j : ℕ) : ℝ :=
  (k.choose j:ℝ) * p^j * (1-p)^(k-j)

def central (j : ℕ) : ℝ := ((2*j).choose j:ℝ) / 4^j

end

/-!
## Elementary binomial moments for the collision mixture

The inverse first moment after translation by one avoids a singular
term at the origin. Its upper bound only uses normalization.
-/

section
open Finset

variable {p : ℝ}

theorem mix_eq_mass (r k j : ℕ) : mix (prob r) k j = binomialMass r k j :=
  (binomialMass_eq r k j).symm

theorem mix_nonneg (hp : 0 ≤ p) (hq : p ≤ 1) (k j : ℕ) : 0 ≤ mix p k j := by
  have h := sub_nonneg.mpr hq
  unfold mix
  positivity

theorem mix_total (p : ℝ) (k : ℕ) :
    ∑ j ∈ range (k+1), mix p k j = 1 := by
  have h := add_pow p (1-p) k
  rw [show p+(1-p) = 1 by ring,one_pow] at h
  rw [h]
  exact sum_congr rfl fun j _ => by unfold mix; ring

theorem mix_step (p : ℝ) (k j : ℕ) :
    mix p (k+1) (j+1) * ((j+1:ℕ):ℝ) = (((k+1:ℕ):ℝ)*p) * mix p k j := by
  have he : ((k+1:ℕ):ℝ) * k.choose j = ((j+1:ℕ):ℝ) * (k+1).choose (j+1) := by
    rw [mul_comm (↑(j+1:ℕ):ℝ)]
    exact_mod_cast Nat.add_one_mul_choose_eq k j
  unfold mix
  rw [Nat.add_sub_add_right,pow_succ p]
  linear_combination -(p^j * p * (1-p)^(k-j)) * he

theorem mix_first (p : ℝ) (k : ℕ) :
    ∑ j ∈ range (k+1), mix p k j * (j:ℝ) = k*p := by
  cases k with
  | zero => simp
  | succ k =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero,mul_zero,add_zero,mix_step, ← mul_sum,mix_total,mul_one]

theorem mix_second (p : ℝ) (k : ℕ) :
    ∑ j ∈ range (k+1), mix p k j * (j:ℝ)^2 = k*p*((k-1:ℝ)*p+1) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [sum_range_succ']
    simp only [sq,← mul_assoc,mix_step,Nat.cast_zero,mul_zero,add_zero]
    rw [show (∑ j ∈ range (k+1), ((↑(k+1:ℕ):ℝ)*p*mix p k j) * (↑(j+1:ℕ):ℝ)) =
        ((↑(k+1:ℕ):ℝ)*p) * ((∑ j ∈ range (k+1), mix p k j * (j:ℝ)) +
          ∑ j ∈ range (k+1), mix p k j) by
      rw [← sum_add_distrib,mul_sum]
      exact sum_congr rfl fun j _ => by rw [Nat.cast_succ j]; ring]
    rw [mix_first,mix_total,Nat.cast_succ]
    ring

theorem mix_variance (p : ℝ) (k : ℕ) :
    ∑ j ∈ range (k+1), mix p k j * ((j:ℝ) - k*p)^2 = k*p*(1-p) := by
  calc
    _ = ∑ j ∈ range (k+1), (mix p k j * (j:ℝ)^2 -
        (2*(k*p)) * (mix p k j * j) + (k*p)^2 * mix p k j) :=
      sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,mix_second,mix_first,mix_total]
      ring

theorem mix_inverse (hp : 0 < p) (hq : p ≤ 1) (k : ℕ) :
    ∑ j ∈ range (k+1), mix p k j / ((j:ℝ)+1) ≤ 1 / (((k:ℝ)+1)*p) := by
  rw [le_div_iff₀ (by positivity),sum_mul]
  refine le_trans (b := ∑ j ∈ range (k+1), mix p (k+1) (j+1))
    (le_of_eq (sum_congr rfl fun j _ => ?_)) ?_
  · have h := mix_step p k j
    rw [Nat.cast_succ,Nat.cast_succ] at h
    rw [div_mul_eq_mul_div,div_eq_iff (by positivity),h,mul_comm]
  · have h := mix_total p (k+1)
    rw [sum_range_succ'] at h
    exact le_trans (le_add_of_nonneg_right (mix_nonneg hp.le hq (k+1) 0)) h.le

end

/-!
## Squeezing a binomial average of reciprocal square roots

Linear bounds in x² and in 1/x² give both sides by the first moment
and inverse first moment. Here x = √(j+1) and the touching point is
A = √(kp). This avoids any approximation of the binomial mass itself.
-/

section
open Finset

variable {p : ℝ} {k : ℕ}

def rootMean (p : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (k+1), mix p k j * (1 / Real.sqrt ((j:ℝ)+1))

private theorem tangent_lo {A x : ℝ} (ha : 0 < A) (hx : 0 < x) :
    3*A^2 - x^2 ≤ 2*A^2 * (A * (1/x)) := by
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg (A-x)) (show 0 ≤ 2*A+x by positivity)]

private theorem tangent_hi {A x : ℝ} (_ha : 0 < A) (hx : 0 < x) :
    2 * (A * (1/x)) ≤ 1 + A^2 / x^2 := by
  field_simp
  nlinarith only [sq_nonneg (A-x)]

theorem root_lower (hp : 0 < p) (hq : p ≤ 1) (hk : 0 < k) :
    1 - 1 / (2*(k*p)) ≤ Real.sqrt (k*p) * rootMean p k := by
  let A := Real.sqrt (k*p)
  have ha : 0 < A := by unfold A; positivity
  have ha' : A^2 = k*p := Real.sq_sqrt (by positivity)
  have h : 3*(k*p) * (∑ j ∈ range (k+1), mix p k j) -
      ((∑ j ∈ range (k+1), mix p k j * (j:ℝ)) + ∑ j ∈ range (k+1), mix p k j) ≤
      2*(k*p) * (A * rootMean p k) := by
    unfold rootMean
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib, mul_sum, mul_sum]
    refine sum_le_sum fun j _ => ?_
    have ht := tangent_lo ha (show 0 < Real.sqrt ((j:ℝ)+1) by positivity)
    rw [ha',Real.sq_sqrt (by positivity)] at ht
    linarith only [mul_le_mul_of_nonneg_left ht (mix_nonneg hp.le hq k j)]
  rw [mix_total,mix_first] at h
  change 1 - 1 / (2*(k*p)) ≤ A * rootMean p k
  rw [sub_le_comm,le_div_iff₀ (by positivity)]
  linarith only [h]

theorem root_upper (hp : 0 < p) (hq : p ≤ 1) (hk : 0 < k) :
    Real.sqrt (k*p) * rootMean p k ≤ 1 := by
  let A := Real.sqrt (k*p)
  have ha : 0 < A := by unfold A; positivity
  have ha' : A^2 = k*p := Real.sq_sqrt (by positivity)
  have h : 2 * (A * rootMean p k) ≤ (∑ j ∈ range (k+1), mix p k j) +
      (k*p) * ∑ j ∈ range (k+1), mix p k j / ((j:ℝ)+1) := by
    unfold rootMean
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have ht := tangent_hi ha (show 0 < Real.sqrt ((j:ℝ)+1) by positivity)
    rw [ha',Real.sq_sqrt (by positivity)] at ht
    refine le_trans (b := mix p k j * (2 * (A * (1/Real.sqrt ((j:ℝ)+1)))))
      (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left ht
        (mix_nonneg hp.le hq k j)).trans_eq (by ring))
  rw [mix_total] at h
  have hx : (k*p) * (1 / (((k:ℝ)+1)*p)) ≤ 1 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    linarith
  change A * rootMean p k ≤ 1
  linarith only [h,(mul_le_mul_of_nonneg_left (mix_inverse hp hq k)
    (by positivity : (0:ℝ) ≤ k*p)).trans hx]

end

/-!
## A binomial mixture for the sum of squared binomial masses

For F = pX+q and G = qX+p with q=1−p, the middle coefficient
of (FG)^k is the collision probability. The alternative expansion
FG = pq(1+X)^2 + (1−4pq)X gives a mixture of central fair-coin masses.
All coefficient extractions are formal and finite.
-/

section
open Finset PowerSeries

def collisionFactor (p q : ℝ) : PowerSeries ℝ := C p * X + C q

def collisionProduct (p : ℝ) : PowerSeries ℝ :=
  collisionFactor p (1-p) * collisionFactor (1-p) p

theorem collision_expansion (p q : ℝ) (A B : PowerSeries ℝ) (k : ℕ) :
    (C p * A + C q * B) ^ k =
      ∑ j ∈ range (k+1), C ((k.choose j : ℝ) * p^j * q^(k-j)) * (A^j * B^(k-j)) := by
  rw [add_pow]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_pow,mul_pow]
  simp only [map_mul,map_pow,map_natCast]
  ring

theorem collisionFactor_coeff (p q : ℝ) (k j : ℕ) :
    PowerSeries.coeff j (collisionFactor p q ^ k) = (k.choose j : ℝ) * p^j * q^(k-j) := by
  have he := collision_expansion p q X 1 k
  rw [mul_one] at he
  rw [collisionFactor,he,map_sum]
  simp only [one_pow,mul_one,PowerSeries.coeff_C_mul_X_pow,sum_ite_eq,mem_range_succ_iff]
  by_cases hj : j ≤ k
  · rw [if_pos hj]
  · rw [if_neg hj,Nat.choose_eq_zero_of_lt (lt_of_not_ge hj),Nat.cast_zero,zero_mul,zero_mul]

theorem collision_coeff (r k : ℕ) :
    collision r k = PowerSeries.coeff k (collisionProduct (prob r) ^ k) := by
  rw [collision,collisionProduct,mul_pow,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range_succ_iff.mp hj
  simp only [collisionFactor_coeff,binomialMass_eq,Nat.choose_symm h,Nat.sub_sub_self h]
  ring

theorem collisionProduct_eq (p : ℝ) :
    collisionProduct p = C (p*(1-p)) * collisionFactor 1 1 ^ 2 +
      C (1 - 4*p*(1-p)) * X := by
  simp only [collisionProduct,collisionFactor,map_mul,map_sub,map_one,map_ofNat]
  ring

theorem collision_eq (r k : ℕ) :
    collision r k =
      ∑ j ∈ range (k+1), mix (4 * prob r * (1-prob r)) k j * central j := by
  rw [collision_coeff,collisionProduct_eq,collision_expansion,map_sum]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range_succ_iff.mp hj
  rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_mul_X_pow',if_pos (Nat.sub_le k j),
    Nat.sub_sub_self h,← pow_mul,collisionFactor_coeff,one_pow,one_pow,mul_one,mul_one,
    mix,central,mul_assoc (4:ℝ),mul_pow (4:ℝ)]
  field_simp

end

/-!
## Central binomial probabilities from the Wallis product

The bounds include the empty split. This matters when the number of
differing entries in the two binomial samples is zero.
-/

section
open Filter Topology

theorem central_pos (j : ℕ) : 0 < central j := by
  have h := Nat.choose_pos (by omega : j ≤ 2*j)
  unfold central
  positivity

theorem central_wallis (j : ℕ) :
    Real.Wallis.W j * (((2:ℝ)*j+1) * central j ^ 2) = 1 := by
  have h : ((2*j).choose j:ℝ) * j.factorial * j.factorial = (2*j).factorial := by
    rw [two_mul j]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial j j
  have hn : (0:ℝ) < ((2*j).choose j:ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : j ≤ 2*j)
  have hf : (0:ℝ) < (j.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hp : (2:ℝ)^(4*j) = (4^j)^2 := by
    calc
      _ = ((2:ℝ)^4)^j := pow_mul _ _ _
      _ = ((4:ℝ)^2)^j := by norm_num
      _ = _ := by rw [← pow_mul,Nat.mul_comm 2 j,pow_mul]
  rw [Real.Wallis.W_eq_factorial_ratio,central]
  rw [hp,← h]
  field_simp

theorem central_scaled_lower (j : ℕ) :
    1 / Real.sqrt Real.pi ≤ Real.sqrt ((j:ℝ)+1) * central j := by
  have hc := central_pos j
  have h := mul_le_mul_of_nonneg_right (Real.Wallis.W_le j)
    (by positivity : 0 ≤ ((2:ℝ)*j+1) * central j ^ 2)
  rw [central_wallis] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,one_pow,Real.sq_sqrt Real.pi_pos.le,mul_pow,Real.sq_sqrt (by positivity)]
  apply (div_le_iff₀ Real.pi_pos).mpr
  linarith only [h,mul_nonneg Real.pi_pos.le (sq_nonneg (central j))]

theorem central_scaled_upper (j : ℕ) :
    Real.sqrt ((j:ℝ)+1) * central j ≤ 1 / Real.sqrt Real.pi + 1 / ((j:ℝ)+1) := by
  have h := mul_le_mul_of_nonneg_right (Real.Wallis.le_W j)
    (by positivity : 0 ≤ ((2:ℝ)*j+1) * central j ^ 2)
  rw [central_wallis] at h
  field_simp at h
  have hp : 1 ≤ Real.sqrt Real.pi :=
    Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
  calc
    _ ≤ ((2:ℝ)*j+2) / ((2*j+1)*Real.sqrt Real.pi) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt (by positivity),div_pow,mul_pow,
        Real.sq_sqrt Real.pi_pos.le]
      field_simp
      simpa only [mul_assoc,mul_comm,mul_left_comm] using h
    _ = 1 / Real.sqrt Real.pi + 1 / (((2:ℝ)*j+1)*Real.sqrt Real.pi) := by
      field_simp
      ring
    _ ≤ _ := by
      refine add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) ?_)
      exact (show (j:ℝ)+1 ≤ 2*j+1 by linarith [Nat.cast_nonneg (α := ℝ) j]).trans
        (le_mul_of_one_le_right (by positivity) hp)

theorem central_lower (j : ℕ) :
    (1 / Real.sqrt Real.pi) * (1 / Real.sqrt ((j:ℝ)+1)) ≤ central j := by
  rw [mul_one_div,div_le_iff₀ (by positivity),mul_comm (central j)]
  exact central_scaled_lower j

theorem central_upper (j : ℕ) :
    central j ≤ (1 / Real.sqrt Real.pi) * (1 / Real.sqrt ((j:ℝ)+1)) + 1 / ((j:ℝ)+1) := by
  have hj : 0 < Real.sqrt ((j:ℝ)+1) := by positivity
  have hb : 1 ≤ Real.sqrt ((j:ℝ)+1) :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_left (Nat.cast_nonneg _))
  rw [mul_one_div]
  apply (mul_le_mul_iff_right₀ hj).mp
  rw [mul_add,mul_div_cancel₀ _ hj.ne']
  exact (central_scaled_upper j).trans
    (add_le_add le_rfl (le_mul_of_one_le_left (by positivity) hb))

theorem central_limit :
    Tendsto (fun j : ℕ => Real.sqrt ((j:ℝ)+1) * central j) atTop
      (𝓝 (1 / Real.sqrt Real.pi)) := by
  have ht : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop := by
    refine tendsto_atTop.2 fun x => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop x)] with j hj
    exact hj.trans (le_add_of_nonneg_right zero_le_one)
  have hu : Tendsto (fun j : ℕ => 1 / ((j:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hh : Tendsto (fun j : ℕ => 1 / Real.sqrt Real.pi + 1 / ((j:ℝ)+1))
      atTop (𝓝 (1 / Real.sqrt Real.pi + 0)) := tendsto_const_nhds.add hu
  rw [add_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    central_scaled_lower central_scaled_upper

end

/-!
## The exact asymptotic collision probability for two binomial counts

The central binomial estimate costs an extra inverse moment. At the
square-root scale this discrepancy vanishes. The binomial success
probability used for the mixture is four times the Bernoulli variance.
-/

section
open Filter Finset Topology

variable {p : ℝ} {r k : ℕ}

def mixedCentral (p : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (k+1), mix p k j * central j

theorem mixed_bounds (hp : 0 < p) (hq : p ≤ 1) (hk : 0 < k) :
    let L := 1 / Real.sqrt Real.pi
    L * (1 - 1 / (2*(k*p))) ≤ Real.sqrt (k*p) * mixedCentral p k ∧
    Real.sqrt (k*p) * mixedCentral p k ≤ L + 1 / Real.sqrt (k*p) := by
  intro L
  have hL : 0 < L := by unfold L; positivity
  have h₁ : L * rootMean p k ≤ mixedCentral p k := by
    rw [rootMean,mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (central_lower j) (mix_nonneg hp.le hq k j)
  have h₂ : mixedCentral p k ≤ L * rootMean p k + 1 / (k*p) := by
    have hm := (mix_inverse hp hq k).trans (one_div_le_one_div_of_le
      (by positivity : 0 < (k:ℝ)*p) (by nlinarith))
    refine le_trans ?_ (add_le_add (le_refl (L * rootMean p k)) hm)
    rw [rootMean,mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    refine (mul_le_mul_of_nonneg_left (central_upper j) (mix_nonneg hp.le hq k j)).trans_eq ?_
    unfold L
    ring
  have hs : 0 < Real.sqrt (k*p) := by positivity
  constructor
  · refine (mul_le_mul_of_nonneg_left (root_lower hp hq hk) hL.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h₁ hs.le
  · refine (mul_le_mul_of_nonneg_left h₂ hs.le).trans ?_
    rw [mul_add,mul_left_comm]
    have h₃ : Real.sqrt (k*p) * (1 / (k*p)) = 1 / Real.sqrt (k*p) := by
      rw [eq_div_iff hs.ne',mul_right_comm,← sq, Real.sq_sqrt (by positivity),
        mul_div_cancel₀ _ (by positivity)]
    rw [h₃]
    exact add_le_add (mul_le_of_le_one_right hL.le (root_upper hp hq hk)) le_rfl

theorem mixed_limit (hp : 0 < p) (hq : p ≤ 1) :
    Tendsto (fun k : ℕ => Real.sqrt k * mixedCentral p k) atTop
      (𝓝 ((1 / Real.sqrt Real.pi) / Real.sqrt p)) := by
  let L := 1 / Real.sqrt Real.pi
  have ht : Tendsto (fun k : ℕ => (k:ℝ)*p) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hp
  have h₁ : Tendsto (fun k : ℕ => L * (1 - 1 / (2*(k*p)))) atTop (𝓝 L) := by
    have hx : Tendsto (fun k : ℕ => 1 / (2*(k*p))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (ht.const_mul_atTop (by norm_num : (0:ℝ) < 2))
    simpa only [sub_zero,mul_one] using
      ((tendsto_const_nhds (x := (1:ℝ))).sub hx).const_mul L
  have h₂ : Tendsto (fun k : ℕ => L + 1 / Real.sqrt (k*p)) atTop (𝓝 L) := by
    have hs : Tendsto (fun k : ℕ => Real.sqrt (k*p)) atTop atTop := by
      simp only [Real.sqrt_eq_rpow]
      exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp ht
    have hx : Tendsto (fun k : ℕ => 1 / Real.sqrt (k*p)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hs
    simpa only [add_zero] using hx.const_add L
  have h₃ : Tendsto (fun k : ℕ => Real.sqrt (k*p) * mixedCentral p k) atTop (𝓝 L) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
      ((eventually_gt_atTop 0).mono fun _ hk => (mixed_bounds hp hq hk).1)
      ((eventually_gt_atTop 0).mono fun _ hk => (mixed_bounds hp hq hk).2)
  refine (h₃.div_const (Real.sqrt p)).congr fun k => ?_
  rw [Real.sqrt_mul (by positivity), mul_right_comm, mul_div_cancel_right₀ _ (by positivity)]

theorem collision_limit (hr : 3 ≤ r) :
    Tendsto (fun k : ℕ => Real.sqrt k * collision r k) atTop
      (𝓝 ((1 / Real.sqrt Real.pi) / Real.sqrt (4 * prob r * (1-prob r)))) := by
  obtain ⟨hp,hq⟩ := prob_bounds hr
  have hp' : 0 < 1 - prob r := sub_pos.mpr hq
  have hs : 4 * prob r * (1-prob r) ≤ 1 := by nlinarith [sq_nonneg (1 - 2 * prob r)]
  exact (mixed_limit (by positivity) hs).congr fun k => by rw [mixedCentral,collision_eq]

end

/-!
## The even part of the weighted collision sum

Write dⱼ for the binomial mass, p for its success probability and q for
1−p. The squared recurrence pairs the even terms (q j dⱼ)² with the odd
terms (p (k−j) dⱼ)² exactly. Replacing the two length factors by their
central values costs a first absolute moment of the squared masses.
Cauchy–Schwarz bounds this moment using the ordinary binomial variance.
-/

section
open Finset Filter Topology
open scoped Classical

variable {r k j : ℕ}

private theorem mass_recurrence (hr : 3 ≤ r) (hj : j ≤ k) :
    (1-prob r) * ((j+1:ℕ):ℝ) * binomialMass r k (j+1) =
      prob r * ((k:ℝ)-j) * binomialMass r k j := by
  have ha := a_pos hr
  have hc : ((j+1:ℕ):ℝ) * k.choose (j+1) = ((k:ℝ)-j) * k.choose j := by
    rw [mul_comm,mul_comm ((k:ℝ)-j),← Nat.cast_sub hj]
    exact_mod_cast Nat.choose_succ_right_eq k j
  have hp : (1-prob r) * a r = prob r := by
    rw [prob]
    field_simp
    ring
  rw [binomialMass,binomialMass,pow_succ]
  calc
    _ = ((1-prob r)*a r) * (((j+1:ℕ):ℝ) * k.choose (j+1)) *
        a r ^ j / (1+a r)^k := by ring
    _ = _ := by rw [hc,hp]; ring

private def evenWeight (r k j : ℕ) : ℝ :=
  if Even j then (j:ℝ) * binomialMass r k j ^ 2 else 0

private def balance (r k j : ℕ) : ℝ :=
  if Even j then ((1-prob r) * (j:ℝ) * binomialMass r k j)^2
  else -(prob r * ((k:ℝ)-j) * binomialMass r k j)^2

private theorem balance_sum (hr : 3 ≤ r) (k : ℕ) :
    ∑ j ∈ range (k+1), balance r k j = 0 := by
  let f := fun j : ℕ =>
    if Even j then ((1-prob r) * (j:ℝ) * binomialMass r k j)^2 else 0
  let g := fun j : ℕ =>
    if Even j then 0 else (prob r * ((k:ℝ)-j) * binomialMass r k j)^2
  have he (j : ℕ) : balance r k j = f j - g j := by
    by_cases h : Even j <;> simp [balance,f,g,h]
  have hs : ∑ j ∈ range (k+1), f j = ∑ j ∈ range (k+1), g j := by
    rw [sum_range_succ' f,sum_range_succ g,show f 0 = 0 by simp [f],
      show g k = 0 by simp [g]]
    refine congrArg (· + (0:ℝ)) (sum_congr rfl fun j hj => ?_)
    have h : Even (j+1) ↔ ¬Even j := by
      constructor
      · rintro ⟨u,hu⟩ ⟨v,hv⟩
        omega
      · intro hn
        refine ⟨(j+1)/2,?_⟩
        by_contra hc
        exact hn ⟨j/2,by omega⟩
    by_cases h₀ : Even j
    · simp only [f,g,if_neg (show ¬Even (j+1) from fun e => (h.mp e) h₀),if_pos h₀]
    · simp only [f,g,if_pos (h.mpr h₀),if_neg h₀,mass_recurrence hr (mem_range.mp hj).le]
  simp only [he,sum_sub_distrib,hs,sub_self]

private theorem parity_cauchy (s : Finset ℕ) (u v : ℕ → ℝ) :
    (∑ i ∈ s, u i * v i)^2 ≤ (∑ i ∈ s, u i ^ 2) * (∑ i ∈ s, v i ^ 2) := by
  have he (i j : ℕ) : (u i * v j - v i * u j)^2 =
      u i ^ 2 * v j ^ 2 + v i ^ 2 * u j ^ 2 -
        (u i * v i) * (u j * v j) - (u i * v i) * (u j * v j) := by ring
  have hn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (u i * v j - v i * u j)^2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul] at hn
  linarith only [hn]

private theorem deviation_sum (hr : 3 ≤ r) (k : ℕ) :
    ∑ j ∈ range (k+1), |(j:ℝ) - k*prob r| * binomialMass r k j ^ 2 ≤
      Real.sqrt k * Real.sqrt (collision r k) := by
  have hp := prob_bounds hr
  have hc : 0 ≤ collision r k := sum_nonneg fun _ _ => sq_nonneg _
  let f := fun j => binomialMass r k j * ((j:ℝ) - k*prob r)^2
  let u := fun j : ℕ => |(j:ℝ) - k*prob r| * binomialMass r k j
  have hf : (∑ j ∈ range (k+1), f j) ≤ (k:ℝ) := by
    have hm := mix_variance (prob r) k
    simp only [mix_eq_mass] at hm
    refine hm.le.trans ?_
    exact (mul_le_of_le_one_right (mul_nonneg (by positivity) hp.1.le) (by linarith [hp.1])).trans
      (mul_le_of_le_one_right (by positivity) hp.2.le)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg k),Real.sq_sqrt hc]
  have hu : (∑ j ∈ range (k+1), u j ^ 2) ≤ (k:ℝ) := by
    refine le_trans (sum_le_sum ?_) hf
    intro j _
    unfold u f
    rw [mul_pow,sq_abs,mul_comm (binomialMass r k j),sq (binomialMass r k j)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (binomialMass_nonneg _ _ _) (binomialMass_le_one _ _ _))
      (sq_nonneg _)
  have he (j : ℕ) : |(j:ℝ) - k*prob r| * binomialMass r k j ^ 2 =
      u j * binomialMass r k j := by unfold u; ring
  simp only [he]
  exact (parity_cauchy _ u (binomialMass r k)).trans (mul_le_mul_of_nonneg_right hu hc)

private theorem even_error {p n x d : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hx : 0 ≤ x) (hn : x ≤ n) :
    |(1-p)^2 * p * n * (2 * (x * d^2) - n*p*d^2) - ((1-p)*x*d)^2| ≤
      2*n * (|x - n*p| * d^2) := by
  have hn' := hx.trans hn
  have ht : |x - n*p| ≤ 2*n := by
    have hh := mul_le_of_le_one_right hn' hp'.le
    have hh' := mul_nonneg hn' hp.le
    rw [abs_le]
    constructor <;> linarith
  have hq : (1-p)^2 ≤ 1 := by nlinarith
  rw [show (1-p)^2 * p * n * (2 * (x * d^2) - n*p*d^2) - ((1-p)*x*d)^2 =
    -((1-p)^2 * (x-n*p)^2 * d^2) by ring,abs_neg,abs_of_nonneg (by positivity)]
  calc
    _ = ((1-p)^2 * |x-n*p|) * (|x-n*p| * d^2) := by
      rw [← sq_abs (x-n*p)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (abs_nonneg _) hq).trans ht) (by positivity)

private theorem odd_error {p n x d : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hx : 0 ≤ x) (hn : x ≤ n) :
    |(1-p)^2 * p * n * (2 * 0 - n*p*d^2) - -(p*(n-x)*d)^2| ≤
      2*n * (|x - n*p| * d^2) := by
  have hn' := hx.trans hn
  have hu : 0 ≤ 2*n-x-n*p := by linarith [mul_le_of_le_one_right hn' hp'.le]
  have ht : 2*n-x-n*p ≤ 2*n := by linarith [mul_nonneg hn' hp.le]
  have hp₂ : p^2 ≤ 1 := by nlinarith
  rw [show (1-p)^2 * p * n * (2 * 0 - n*p*d^2) - -(p*(n-x)*d)^2 =
    -(p^2 * (2*n-x-n*p) * ((x-n*p)*d^2)) by ring, abs_neg, abs_mul,
    abs_of_nonneg (mul_nonneg (sq_nonneg p) hu),abs_mul,abs_of_nonneg (sq_nonneg d)]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hu hp₂).trans ht) (by positivity)

private def parityFactor (r : ℕ) : ℝ := (1-prob r)^2 * prob r

private theorem parityFactor_pos (hr : 3 ≤ r) : 0 < parityFactor r := by
  have hp := (prob_bounds hr).1
  have hq := sub_pos.mpr (prob_bounds hr).2
  unfold parityFactor
  positivity

private theorem parity_error (hr : 3 ≤ r) (hk : 0 < k) :
    |parityFactor r * (2 * (∑ j ∈ range (k+1), evenWeight r k j) -
      (k:ℝ)*prob r*collision r k)| ≤ 2 * (Real.sqrt k * Real.sqrt (collision r k)) := by
  have hp := prob_bounds hr
  have hp' : (0:ℝ) < k := by exact_mod_cast hk
  apply le_of_mul_le_mul_left _ hp'
  rw [← abs_of_pos hp',← abs_mul,abs_of_pos hp']
  calc
    _ = |∑ j ∈ range (k+1), (parityFactor r * k *
        (2 * evenWeight r k j - (k:ℝ)*prob r*binomialMass r k j^2) - balance r k j)| := by
      rw [sum_sub_distrib,balance_sum hr,sub_zero,← mul_sum,sum_sub_distrib,
        ← mul_sum,← mul_sum,collision]
      apply congrArg (fun x : ℝ => |x|)
      ring
    _ ≤ ∑ j ∈ range (k+1), 2*(k:ℝ) *
        (|(j:ℝ)-k*prob r| * binomialMass r k j^2) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
      have hj' : (j:ℝ) ≤ k := Nat.cast_le.mpr (mem_range_succ_iff.mp hj)
      rw [evenWeight,balance,parityFactor]
      by_cases he : Even j
      · rw [if_pos he,if_pos he]
        exact even_error hp.1 hp.2 (Nat.cast_nonneg j) hj'
      · rw [if_neg he,if_neg he]
        exact odd_error hp.1 hp.2 (Nat.cast_nonneg j) hj'
    _ ≤ _ := by
      rw [← mul_sum,← mul_assoc (k:ℝ),mul_comm (k:ℝ) 2]
      exact mul_le_mul_of_nonneg_left (deviation_sum hr k) (by positivity)

private def retained (r k : ℕ) : ℝ :=
  ∑ j ∈ (range (k+1)).filter (fun j => 4 ≤ j ∧ Even j),
    (j:ℝ) * binomialMass r k j ^ 2

private theorem small_rows (r k : ℕ) :
    |retained r k - ∑ j ∈ range (k+1), evenWeight r k j| ≤ 3 := by
  rw [retained,sum_filter,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range (k+1), 3 * binomialMass r k j := by
      refine sum_le_sum fun j _ => ?_
      have hp := binomialMass_nonneg r k j
      by_cases he : Even j
      · rw [evenWeight,if_pos he]
        by_cases hj : 4 ≤ j
        · rw [if_pos ⟨hj,he⟩,sub_self,abs_zero]
          positivity
        · rw [if_neg (fun h => hj h.1),zero_sub,abs_neg,abs_of_nonneg (by positivity),sq]
          exact mul_le_mul (by exact_mod_cast (show j ≤ 3 by omega))
            (mul_le_of_le_one_right hp (binomialMass_le_one _ _ _)) (by positivity) (by norm_num)
      · rw [evenWeight,if_neg he,if_neg (fun h => he h.2),sub_self,abs_zero]
        positivity
    _ = _ := by rw [← mul_sum,binomialMass_total,mul_one]

private theorem scaled_error (hr : 3 ≤ r) (hk : 0 < k) :
    |retained r k / Real.sqrt k - prob r * (Real.sqrt k * collision r k) / 2| ≤
      3 / Real.sqrt k + Real.sqrt (collision r k) / parityFactor r := by
  let E := ∑ j ∈ range (k+1), evenWeight r k j
  have hd := parityFactor_pos hr
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have hs := Real.sqrt_pos.mpr hp
  refine (abs_sub_le _ (E / Real.sqrt k) _).trans (add_le_add ?_ ?_)
  · rw [← sub_div,abs_div,abs_of_pos hs]
    exact div_le_div_of_nonneg_right (small_rows _ _) hs.le
  · have he : E / Real.sqrt k - prob r * (Real.sqrt k * collision r k) / 2 =
        parityFactor r * (2 * E - (k:ℝ)*prob r*collision r k) /
          (2 * parityFactor r * Real.sqrt k) := by
      rw [show (k:ℝ)*prob r*collision r k = (Real.sqrt k)^2*prob r*collision r k by
        rw [Real.sq_sqrt hp.le]]
      field_simp
    rw [he,abs_div,abs_of_pos (by positivity : 0 < 2 * parityFactor r * Real.sqrt k)]
    refine (div_le_div_of_nonneg_right (parity_error hr hk) (by positivity)).trans_eq ?_
    field_simp

/-- An asymptotic for the collision probability implies the variance limit
after both the parity restriction and the exclusion of the double edge. -/
theorem parity_limit {L : ℝ} (hr : 3 ≤ r)
    (h : Tendsto (fun k : ℕ => Real.sqrt k * collision r k) atTop (𝓝 L)) :
    Tendsto (fun k : ℕ =>
      (∑ j ∈ (range (k+1)).filter (fun j => 4 ≤ j ∧ Even j),
        (j:ℝ) * binomialMass r k j ^ 2) / Real.sqrt k) atTop (𝓝 (prob r * L / 2)) := by
  have hs : Tendsto (fun k : ℕ => Real.sqrt k) atTop atTop := by
    simp only [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (collision r) atTop (𝓝 0) := by
    refine (h.div_atTop hs).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < k from hk) : (0:ℝ) < k)).ne'
  have hu := ((tendsto_const_nhds (x := (3:ℝ))).div_atTop hs).add
    (hc.sqrt.div_const (parityFactor r))
  rw [Real.sqrt_zero,zero_div,add_zero] at hu
  have ht := (h.const_mul (prob r)).div_const 2
  have hl := ht.sub hu
  have hh := ht.add hu
  rw [sub_zero] at hl
  rw [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hv := (abs_le.mp (scaled_error hr hk)).1
    change prob r * (Real.sqrt k * collision r k) / 2 -
      (3 / Real.sqrt k + Real.sqrt (collision r k) / parityFactor r) ≤ retained r k / Real.sqrt k
    linarith only [hv]
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hv := (abs_le.mp (scaled_error hr hk)).2
    change retained r k / Real.sqrt k ≤ prob r * (Real.sqrt k * collision r k) / 2 +
      (3 / Real.sqrt k + Real.sqrt (collision r k) / parityFactor r)
    linarith only [hv]

end

/-!
## Variance parameter of the normalized linear Poisson statistic

The limiting variance comes from the full binomial collision probability,
the edge-length parity restriction and the factor of the selected length.
-/

section
open Filter Finset Topology

variable {r : ℕ}

def varianceConstant (r : ℕ) := Real.sqrt (Real.sqrt ((r:ℝ)-1)) / (4 * Real.sqrt Real.pi)

theorem varianceConstant_eq (hr : 3 ≤ r) :
    prob r * ((1 / Real.sqrt Real.pi) / Real.sqrt (4 * prob r * (1-prob r))) / 2 =
      varianceConstant r := by
  obtain ⟨hp,hq⟩ := prob_bounds hr
  have ha := a_pos hr
  have hq' := sub_pos.mpr hq
  change _ = Real.sqrt (a r) / (4 * Real.sqrt Real.pi)
  have hπ := Real.pi_pos
  have he : prob r = a r * (1-prob r) := by unfold prob; field_simp; ring
  have h₁ : 0 < Real.sqrt (4 * prob r * (1-prob r)) := by positivity
  have h₂ : 0 < Real.sqrt Real.pi := by positivity
  have h : Real.sqrt (a r) * Real.sqrt (4 * prob r * (1-prob r)) = 2 * prob r := by
    rw [← Real.sqrt_mul ha.le]
    have hx : a r * (4 * prob r * (1-prob r)) = (2 * prob r)^2 := by
      linear_combination -4 * prob r * he
    rw [hx,Real.sqrt_sq (by positivity)]
  field_simp
  rw [mul_comm 4 (prob r)] at h
  nlinarith only [h]

theorem variance_scale_limit (hr : 3 ≤ r) :
    Tendsto (fun k : ℕ => ∑ j ∈ range (k+1),
      scaledWeight r k j ^ 2 * Inventory.parameter r j) atTop (𝓝 (varianceConstant r)) := by
  rw [← varianceConstant_eq hr]
  refine (parity_limit hr (collision_limit hr)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
  exact (scaled_variance hr hk).symm

end

end Virial.RandomMatching.Profile
