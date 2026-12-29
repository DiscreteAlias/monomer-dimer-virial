import Virial.RandomNoiseIndependent

/-! Removing the distinct-vertex restriction costs a quadratic collision factor. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open scoped Fin.NatCast
variable {n r d k : ℕ} {A : ℝ} {v : Stub n r → Fin d}

private theorem desc_lower {d k : ℕ} (hd : 0 < d) (hk : k ≤ d) {z : ℝ}
    (hz : (k:ℝ)^2/d ≤ z) : (1-z) * (d:ℝ)^k ≤ d.descFactorial k := by
  have hp : 0 < (d:ℝ) := by positivity
  have hu : (k:ℝ)/d ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hk)
  have hb := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ -((k:ℝ)/d)) k
  calc
    _ ≤ (1 - (k:ℝ)^2/d) * (d:ℝ)^k :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left hz 1) (by positivity)
    _ = (1 + (k:ℝ)*(-((k:ℝ)/d))) * (d:ℝ)^k := by ring
    _ ≤ (1 + -((k:ℝ)/d))^k * (d:ℝ)^k := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = ((d:ℝ)-k)^k := by
      rw [← mul_pow, add_mul,one_mul,neg_mul,div_mul_cancel₀ _ hp.ne',sub_eq_add_neg]
    _ ≤ _ := by
      rw [← Nat.cast_sub hk]
      exact_mod_cast le_trans (Nat.pow_le_pow_left (show d-k ≤ d+1-k by omega) k)
        (Nat.pow_sub_le_descFactorial d k)

def turns (r : ℕ) : ℝ := (r * (r-1) : ℕ)

theorem missing_card (hn : 0 < n) (hk : k ≤ n) :
    let W := (univ : Finset (Side n r k × Side n r k)) \ paths n r k
    (W.card : ℝ) ≤ 2 * ((k:ℝ)^2/n) * ((n:ℝ) * turns r)^(2*k) := by
  intro W
  have hv : (univ : Finset (Side n r k × Side n r k)).card = (n*(r*(r-1)))^k * (n*(r*(r-1)))^k := by
    simp only [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Turn,Side,slots_total]
  have hh := card_le_card (subset_univ (paths n r k))
  have hd := desc_lower hn hk le_rfl
  have hl : (n.descFactorial k:ℝ) ≤ (n:ℝ)^k := by exact_mod_cast Nat.descFactorial_le_pow n k
  have hm := mul_le_mul_of_nonneg_left (show (n:ℝ)^k - n.descFactorial k ≤
      (k:ℝ)^2/n * (n:ℝ)^k by linarith) (show 0 ≤ (n:ℝ)^k + n.descFactorial k by positivity)
  have hq : ((n:ℝ)^k)^2 - (n.descFactorial k:ℝ)^2 ≤ 2*((k:ℝ)^2/n)*((n:ℝ)^k)^2 := by
    linarith [mul_le_mul_of_nonneg_right hl
      (show 0 ≤ (k:ℝ)^2/n * (n:ℝ)^k by positivity)]
  unfold W
  rw [card_sdiff_of_subset (subset_univ _),Nat.cast_sub hh,hv,paths,card_product,available_card]
  simp only [Nat.cast_mul,Nat.cast_pow]
  rw [← Nat.cast_mul (α := ℝ) r (r-1)]
  change ((n:ℝ)*turns r)^k * ((n:ℝ)*turns r)^k -
    ((n.descFactorial k:ℝ)*turns r^k)*((n.descFactorial k:ℝ)*turns r^k) ≤ _
  rw [mul_comm 2 k,pow_mul,mul_pow]
  linarith [mul_le_mul_of_nonneg_right hq (sq_nonneg ((turns r)^k))]

variable [NeZero k]
def full (u v : Stub n r → Fin d) (k : ℕ) [NeZero k] :=
  ∑ s : Side n r k, ∑ t : Side n r k, costWord u v s t

def distinctSum (u v : Stub n r → Fin d) (k : ℕ) [NeZero k] :=
  ∑ w ∈ paths n r k, costWord u v w.1 w.2

theorem remove_repeats (u : Stub n r → Fin d) (hv : large v A) (hA : 0 ≤ A)
    (hn : 0 < n) (hk : k ≤ n) :
    0 ≤ full u v k - distinctSum u v k ∧
      full u v k - distinctSum u v k ≤ 2*((k:ℝ)^2/n)*(turns r*A)^(2*k) := by
  let g := fun w : Side n r k × Side n r k => costWord u v w.1 w.2
  let W := (univ : Finset (Side n r k × Side n r k)) \ paths n r k
  have he : full u v k - distinctSum u v k = ∑ w ∈ W, g w := by
    rw [show full u v k = ∑ w, g w by rw [Fintype.sum_prod_type]; rfl]
    exact sub_eq_iff_eq_add.mpr (sum_sdiff (subset_univ (paths n r k))).symm
  rw [he]
  have ht := edge_small u hv hA hn
  constructor
  · refine sum_nonneg fun w _ => prod_nonneg fun i _ => ?_
    exact mul_nonneg (ht _ _).1 (ht _ _).1
  calc
    _ ≤ ∑ _w ∈ W, (A/n)^(2*k) := by
      refine sum_le_sum fun w _ => ?_
      have eq : (A/n)^(2*k) = ∏ _i : Fin k, (A/n)*(A/n) := by
        rw [prod_const,card_univ,Fintype.card_fin,pow_mul,sq]
      rw [eq]
      refine prod_le_prod (fun _ _ => mul_nonneg (ht _ _).1 (ht _ _).1) ?_
      intro i _
      exact mul_le_mul (ht _ _).2 (ht _ _).2 (ht _ _).1 (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (missing_card (r := r) hn hk) (by positivity)).trans_eq ?_
      rw [mul_assoc (2*_ : ℝ),← mul_pow,show (n:ℝ)*turns r*(A/n) = turns r*A by field_simp]

end Virial.RandomMatching.Inverse.Noise
