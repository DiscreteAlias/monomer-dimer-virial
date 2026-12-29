import Virial.RandomBicycleWeight
import Virial.RandomBicycleRepeat

/-!
# Exact coefficient expansions for the two path sums

Both expansions truncate at the target order. The reciprocal identity
is telescoped inside a coefficient, so no absolute rearrangement of
an infinite series is needed.
-/
noncomputable section
open Finset
open PowerSeries (X)
namespace Virial.RandomMatching.Bicycle

theorem unroll (f : Series) (t : ℕ) {j : ℕ} (hj : 0 < j) :
    term t (f * cycleFactor j) =
      ∑ i ∈ range (t+1), (-1:ℝ)^i * term t (f * X^(i*j)) := by
  let tail := fun i : ℕ => (-1:ℝ)^i * term t (f * X^(i*j) * cycleFactor j)
  have he : cycleFactor j * (1 + X^j) = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp [hj.ne'])
  have hs (i : ℕ) : (-1:ℝ)^i * term t (f * X^(i*j)) = tail i - tail (i+1) := by
    have h : f * X^(i*j) = f * X^(i*j) * cycleFactor j +
        f * X^((i+1)*j) * cycleFactor j := by
      rw [Nat.add_mul,one_mul,pow_add]
      calc
        _ = f * X^(i*j) * (cycleFactor j * (1 + X^j)) := by rw [he,mul_one]
        _ = _ := by ring
    unfold tail
    rw [h,map_add,pow_succ]
    ring
  have hz : tail (t+1) = 0 := by
    have h : t < (t+1)*j := by
      have := Nat.mul_le_mul_left (t+1) hj
      omega
    unfold tail
    rw [mul_comm f,mul_assoc,term,PowerSeries.coeff_X_pow_mul',if_neg (not_le.mpr h),mul_zero]
  rw [sum_congr rfl (fun i _ => hs i),sum_range_sub',hz,sub_zero]
  simp [tail]

theorem stretch_coeff (K : ℕ → ℝ) (a : ℕ) {n t : ℕ} (hn : n ≤ t) :
    term n (stretch K a) =
      ∑ p ∈ range (t+1), K p * term n (X^((a+1)*p)) := by
  simp only [term,stretch,PowerSeries.coeff_mk,PowerSeries.coeff_X_pow]
  by_cases hd : a+1 ∣ n
  · rw [if_pos hd,sum_eq_single_of_mem (n/(a+1))
      (mem_range_succ_iff.mpr ((Nat.div_le_self _ _).trans hn))]
    · simp [Nat.mul_div_cancel' hd]
    · intro k _ hk
      have hne : n ≠ (a+1)*k := by
        intro he
        apply hk
        rw [he,Nat.mul_div_cancel_left _ (by omega)]
      simp [hne,Ne.symm hne]
  · rw [if_neg hd]
    symm
    exact sum_eq_zero fun k _ => by
      have hne : n ≠ (a+1)*k := fun h => hd ⟨k,h⟩
      simp [hne,Ne.symm hne]

theorem extract_path (f : Series) (K : ℕ → ℝ) (a t : ℕ) :
    term t (f * stretch K a) =
      ∑ p ∈ range (t+1), K p * term t (f * X^((a+1)*p)) := by
  simp only [term,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [stretch_coeff K a (Nat.sub_le t i),mul_sum]
  exact sum_congr rfl fun p _ => by ring

def cycleBlock (f : Series) (x y z : ℕ) (b : Bool) :=
  f * (if b then cycleFactor z else 1) * cycleFactor y * cycleFactor x

theorem optional (f : Series) (t z : ℕ) (b : Bool) (hz : b = true → 0 < z) :
    term t (f * (if b then cycleFactor z else 1)) =
    ∑ k ∈ range (if b then t+1 else 1), (-1:ℝ)^k * term t (f * X^(k*z)) := by
  cases b with
  | true => exact unroll f t (hz rfl)
  | false => simp

theorem block_expansion (f : Series) (t x y z : ℕ) (b : Bool)
    (hx : 0 < x) (hy : 0 < y) (hz : b = true → 0 < z) :
    term t (cycleBlock f x y z b) =
      ∑ i ∈ range (t+1), ∑ j ∈ range (t+1),
        ∑ k ∈ range (if b then t+1 else 1),
          (-1:ℝ)^(i+j+k) * term t (f * X^(i*x+j*y+k*z)) := by
  rw [cycleBlock,unroll _ t hx]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_right_comm _ (cycleFactor y),unroll _ t hy,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  let g := if b then cycleFactor z else (1 : Series)
  have he : f * g * X^(i*x) * X^(j*y) = (f * X^(i*x) * X^(j*y)) * g := by ring
  rw [he]
  unfold g
  rw [optional _ t z b hz,mul_sum,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [pow_add,pow_add,pow_add,pow_add]
  simp only [mul_assoc]

def Route.length (v : Route) (p q : ℕ) := v.fixed + v.first*p + v.second*q

def blockWeight (t h : ℕ) (v : Routes) (b : Bool) (p q : ℕ) :=
  term t (cycleBlock (diff^3 * X^(h+p+q)) (v.x.length p q)
    (v.y.length p q) (v.z.length p q) b)

def placed (t h : ℕ) (v : Routes) (i j k p q : ℕ) :=
  (-1:ℝ)^(i+j+k) * term t
    (diff^3 * X^(h+p+q) * X^(i*v.x.length p q+j*v.y.length p q+k*v.z.length p q))

theorem variable_exponents (v : Routes) (h i j k p q : ℕ) :
    h + v.uses Route.fixed i j k + (v.uses Route.first i j k + 1)*p +
        (v.uses Route.second i j k + 1)*q =
      (h+p+q) + (i*v.x.length p q+j*v.y.length p q+k*v.z.length p q) := by
  unfold Routes.uses Route.length
  ring

end Virial.RandomMatching.Bicycle
