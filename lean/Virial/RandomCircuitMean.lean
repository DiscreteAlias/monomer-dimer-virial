import Virial.RandomCircuitFits
import Virial.RandomScalarCard
import Virial.RandomScalarFixed
import Virial.RandomCircuitRate

/-!
# Exact finite means from row relabelling

At length 2a the number of prescriptions is a constant times (n choose a)².
The already identified fixed-order limit determines this constant without
a choice of root or orientation. The uniform error is quadratic in length.
-/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Stein
open Inventory
variable {n r a m : ℕ}

private theorem cMean_scaled (hr : 3 ≤ r) (ha : 0 < a) (i : Fin (m+1))
    (hi : i.val = 2*a) (n : ℕ) :
    cMean n r i.val * (((n*r).descFactorial i.val : ℝ) / (n:ℝ)^i.val) =
      ((n.choose a:ℝ)/(n:ℝ)^a)^2 * (circuitPatterns a r m i).card := by
  rw [← mul_div_assoc, cMean_patterns_mul n r i,
    Scalar.circuitPatterns_card ha (by omega : 0 < r) i hi, Nat.cast_mul, Nat.cast_pow,
    div_pow, ← pow_mul, mul_comm a 2, ← hi,div_mul_eq_mul_div]

theorem cMean_exact (hr : 3 ≤ r) (ha : 0 < a) (i : Fin (m+1)) (hi : i.val = 2*a) (n : ℕ) :
    cMean n r i.val * (n*r).descFactorial i.val =
      center r i.val * (r:ℝ)^i.val * (n.descFactorial a : ℝ)^2 := by
  let W := ((circuitPatterns a r m i).card:ℝ)
  have h₁ := (cMean_limit hr i.val).mul
    (Occupancy.desc_limit (by omega : 0 < r) i.val)
  have h₂ : Tendsto (fun n : ℕ => (n.choose a:ℝ)/(n:ℝ)^a) atTop
      (𝓝 (1/(a.factorial:ℝ))) := by
    simpa using Occupancy.choose_limit (r := 1) (by decide) a
  have he : center r i.val * (r:ℝ)^i.val = (1 / (a.factorial:ℝ))^2 * W :=
    tendsto_nhds_unique (h₁.congr' (Eventually.of_forall (cMean_scaled hr ha i hi)))
      ((h₂.pow 2).mul_const W)
  have hf : (a.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  rw [cMean_patterns_mul n r i,Scalar.circuitPatterns_card ha (by omega : 0 < r) i hi,
    he,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul]
  unfold W
  field_simp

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

private theorem mean_sandwich {A B V D L z : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hv : 0 < V) (hz : 0 ≤ z) (hz' : z ≤ 1/2)
    (hd : (1-z)*V ≤ D) (hd' : D ≤ V) (hl : (1-2*z)*V ≤ L) (hl' : L ≤ V)
    (he : A * D = B * L) : |B-A| ≤ 2*z*B := by
  have h₁ : (1-z)*A ≤ B := by
    apply (mul_le_mul_iff_left₀ hv).mp
    linarith only [he,mul_le_mul_of_nonneg_left hd ha,mul_le_mul_of_nonneg_left hl' hb]
  have h₂ : (1-2*z)*B ≤ A := by
    apply (mul_le_mul_iff_left₀ hv).mp
    linarith only [he,mul_le_mul_of_nonneg_left hd' ha,mul_le_mul_of_nonneg_left hl hb]
  have h₃ : A ≤ 2*B := by linarith only [h₁,mul_le_mul_of_nonneg_right hz' ha]
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ hz]

theorem cMean_error (hr : 3 ≤ r) (hn : 0 < n) (hm : m ≤ n)
    (hz : (m:ℝ)^2/n ≤ 1/2) (ha : 0 < a) (i : Fin (m+1)) (hi : i.val = 2*a) :
    |center r i.val - cMean n r i.val| ≤ 2*((m:ℝ)^2/n) * center r i.val := by
  let z := (m:ℝ)^2/n
  have hz₀ : 0 ≤ z := by unfold z; positivity
  have hr₀ : 0 < r := by omega
  have hn' : n ≤ n*r := Nat.le_mul_of_pos_right n hr₀
  have him : i.val ≤ m := by omega
  have hsn : (0:ℝ) < n := by positivity
  have hd : (1-z) * ((↑(n*r):ℝ))^i.val ≤ (n*r).descFactorial i.val := by
    apply desc_lower (by positivity) (him.trans (hm.trans hn'))
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr him) _)
      hsn (Nat.cast_le.mpr hn')
  have hl : (1-z)*(n:ℝ)^a ≤ n.descFactorial a :=
    desc_lower hn (by omega) (div_le_div_of_nonneg_right (pow_le_pow_left₀
      (by positivity) (Nat.cast_le.mpr (show a ≤ m by omega)) _) hsn.le)
  have he : ((↑(n*r):ℝ))^i.val = (r:ℝ)^i.val * ((n:ℝ)^a)^2 := by
    rw [Nat.cast_mul,mul_pow,← pow_mul, mul_comm a 2, ← hi, mul_comm]
  have hv : (0:ℝ) < (↑(n*r):ℝ)^i.val := by positivity
  have hc : 0 ≤ center r i.val := by
    rw [hi,center_even hr]
    have : (3:ℝ) ≤ r := by exact_mod_cast hr
    have : 0 ≤ (r:ℝ)-1 := by linarith
    positivity
  refine mean_sandwich (A := cMean n r i.val) (B := center r i.val)
    (L := (r:ℝ)^i.val * (n.descFactorial a:ℝ)^2)
    (pairAvg_nonneg (fun p => circuitCount_nonneg p _)) hc hv hz₀ hz hd ?_ ?_ ?_ ?_
  · exact_mod_cast Nat.descFactorial_le_pow (n*r) i.val
  · rw [he,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hz' : 0 ≤ 1-z := by linarith
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hl 2)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg z]) (by positivity)
  · rw [he]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.descFactorial_le_pow n a) 2
  · rw [cMean_exact hr ha i hi n,mul_assoc]

theorem means_error (hr : 3 ≤ r) (hn : 0 < n) (hm : m ≤ n)
    (hz : (m:ℝ)^2/n ≤ 1/2) (i : Fin (m+1)) :
    |rawParameter r i.val - means (circuitPatterns n r m) i| ≤
      forceRate n r (2*m) * ((r:ℝ)-1)^i.val := by
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hq : 0 ≤ (r:ℝ)-1 := by linarith
  by_cases h : Scalar.active i.val
  · obtain ⟨a,ha,hi⟩ : ∃ a : ℕ, 0 < a ∧ i.val = 2*a := by
      rcases h with h | ⟨h,a,he⟩
      · exact ⟨1,by decide,by omega⟩
      · exact ⟨a,by omega,by omega⟩
    rw [circuitPatterns_mean,← Scalar.active_center hr h]
    refine (cMean_error hr hn hm hz ha i hi).trans ?_
    apply le_trans (mul_le_mul_of_nonneg_left (center_le hr i.val) (by positivity))
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [forceRate,← mul_div_assoc, Nat.cast_mul,Nat.cast_ofNat]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hu : (m:ℝ) ≤ (2*(m:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hh : (m:ℝ)^2 ≤ (2*(m:ℝ)+1)^4 := by
      rw [show (4:ℕ) = 2*2 by decide,pow_mul]
      exact pow_le_pow_left₀ (by positivity) hu 2
    exact mul_le_mul (by nlinarith) hh (by positivity) (by positivity)
  · have hx : means (circuitPatterns n r m) i = 0 := by
      rw [← count_mean]
      simp only [circuitPatterns_counts, Scalar.inactive_observed i h, Nat.cast_zero,
        pairAvg_const]
    have h₀ : rawParameter r i.val = 0 := by
      have hi : i.val ≠ 2 := fun hh => h (Or.inl hh)
      have hh : ¬(4 ≤ i.val ∧ Even i.val) := fun hh => h (Or.inr hh)
      rw [rawParameter,if_neg hi,parameter,if_neg hh]
    rw [hx,h₀,sub_zero,abs_zero]
    exact mul_nonneg (forceRate_nonneg _ _ _) (by positivity)

end Virial.RandomMatching.Stein
