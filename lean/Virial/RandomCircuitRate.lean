import Virial.RandomCircuitOverlapMean
import Virial.RandomCircuitDiscrepancy

/-!
# A uniform averaged discrepancy estimate for circuit prescriptions

The mixed second moment splits into the diagonal, disjoint pairs and
the distinct intersecting pairs. The diagonal cancels the deletion in
the size-biased count. At every pair of lengths with sum at most M
the remaining expectations cost at most a quartic in M divided by n,
times the exponential factor for the two lengths.
-/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Stein

variable {n r M i k e : ℕ}

def forceRate (n r M : ℕ) : ℝ := 200000 * (r:ℝ)^2 * ((M:ℝ)+1)^4 / n

theorem forceRate_nonneg (n r M : ℕ) : 0 ≤ forceRate n r M := by
  unfold forceRate
  positivity

private theorem mul_loss {A x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2)
    (ha : 0 ≤ A) (h : (1-x) * A ≤ y) : A - y ≤ 2*x*y := by
  have h₁ : A ≤ 2*y := by
    linarith only [h,mul_le_mul_of_nonneg_right hx' ha]
  linarith only [h,mul_le_mul_of_nonneg_left h₁ hx]

theorem crossError_overlap (hn : 0 < n) (hr : 0 < r) (hl : loss n r i k ≤ 1/2) :
    crossError n r i k ≤
      pairAvg (fun p : Pairing n r => ((Overlap.pairs p i k).card:ℝ)) +
        6 * loss n r i k * occMean n r i * occMean n r k := by
  let A := pairAvg (fun p : Pairing n r => apart (circuits p i) (circuits p k))
  have ha : 0 ≤ A := pairAvg_nonneg fun _ => by unfold apart; positivity
  have hp : (1-loss n r i k) * A ≤ cMean n r k * cMean n r i :=
    (apart_bounds hn hr (local_circuit n r i) (local_circuit n r k)
      (fun p => circuits_sub p i) (fun p => circuits_sub p k)).2
  have h₀ : 0 ≤ loss n r i k := by unfold loss; positivity
  have hi : cMean n r i ≤ occMean n r i := pairAvg_mono fun p => circuitCount_le p i
  have hk : cMean n r k ≤ occMean n r k := pairAvg_mono fun p => circuitCount_le p k
  have hi' : 0 ≤ cMean n r i := pairAvg_nonneg fun p => circuitCount_nonneg p i
  have hk' : 0 ≤ occMean n r k := pairAvg_nonneg fun _ => Nat.cast_nonneg _
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul hk hi hi' hk') h₀
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi hk') h₀
  have he : pairAvg (fun p : Pairing n r => circuitCount p i * circuitCount p k) =
      A + (if i = k then cMean n r i else 0) +
        pairAvg (fun p : Pairing n r => ((Overlap.pairs p i k).card:ℝ)) := by
    by_cases h : i = k
    · simp only [Overlap.product,if_pos h,pairAvg_add,A,cMean]
    · simp only [Overlap.product,if_neg h,pairAvg_add,pairAvg_const,A]
  rw [crossError,he,forcedLoss]
  linarith only [mul_loss h₀ hl ha hp,h₁,h₂]

theorem occMean_bound (hr : 3 ≤ r) (hn : 0 < n) (he : e ≤ n)
    (hz : (e:ℝ)^2/n ≤ 1/2) (hu : Overlap.scaledLoss n r e ≤ 1/2) :
    occMean n r e ≤ 8 * ((r:ℝ)-1)^e := by
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hq : 0 ≤ ((r:ℝ)-1)^e := pow_nonneg (by linarith) _
  have hl : Excess.loss n r e ≤ 1/2 := by
    unfold Overlap.scaledLoss at hu
    linarith only [hu]
  have hx := (Excess.finite_excess hr hn he hz hl).1
  rw [pairAvg_exceptionalPairs, ← pairAvg_eligiblePairs] at hx
  have hd := (abs_le.mp (double_mean_error hr hn he hz)).2
  unfold occMean
  linarith only [hx,hd,occSeries_le hr e,mul_le_mul_of_nonneg_right hl hq,
    mul_le_mul_of_nonneg_right hz hq]

private theorem loss_le_square (hr : 3 ≤ r) (hik : i+k ≤ M) :
    loss n r i k ≤ (M:ℝ)^2/n := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hi : (i:ℝ) ≤ M := by exact_mod_cast (show i ≤ M by omega)
  have hk : (k:ℝ) ≤ M := by exact_mod_cast (show k ≤ M by omega)
  unfold loss
  rw [sq]
  by_cases hn : n = 0
  · simp [hn]
  · have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    exact (div_le_div_of_nonneg_left (by positivity) hn'
      (le_mul_of_one_le_right hn'.le hr')).trans
        (div_le_div_of_nonneg_right (mul_le_mul hi hk (by positivity) (by positivity)) hn'.le)

private theorem cost_bound (hr : 3 ≤ r) (n M : ℕ) :
    ((M:ℝ)+1) * (12 * Overlap.scaledLoss n r M) + 384 * ((M:ℝ)^2 / n) ≤
      forceRate n r M := by
  have hc : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have ht : 1 ≤ (M:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hm : (M:ℝ) ≤ (M:ℝ)+1 := by linarith
  have h₃ : ((M:ℝ)+1) * (M:ℝ)^3 ≤ ((M:ℝ)+1)^4 := by
    rw [show ((M:ℝ)+1)^4 = ((M:ℝ)+1) * ((M:ℝ)+1)^3 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm _) (by positivity)
  have h₂ : (M:ℝ)^2 ≤ (r:ℝ)^2 * ((M:ℝ)+1)^4 :=
    (pow_le_pow_left₀ (by positivity) hm 2).trans
      ((pow_le_pow_right₀ ht (by decide : 2 ≤ 4)).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hc)))
  unfold forceRate Overlap.scaledLoss Excess.loss
  calc
    _ = (196608 * (r:ℝ)^2 * ((M:ℝ)+1) * (M:ℝ)^3 + 384*(M:ℝ)^2) / n := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg (r:ℝ)),h₂,
        show 0 ≤ (r:ℝ)^2*((M:ℝ)+1)^4 by positivity]

theorem crossError_bound (hr : 3 ≤ r) (hn : 0 < n) (hM : M ≤ n)
    (hz : (M:ℝ)^2/n ≤ 1/2) (hu : Overlap.scaledLoss n r M ≤ 1/2) (hik : i+k ≤ M) :
    crossError n r i k ≤ forceRate n r M * ((r:ℝ)-1)^(i+k) := by
  have h₁ {a : ℕ} (ha : a ≤ M) : (a:ℝ)^2/n ≤ 1/2 := by
    refine le_trans ?_ hz
    gcongr
  have h₂ {a : ℕ} (ha : a ≤ M) :
      Overlap.scaledLoss n r a ≤ Overlap.scaledLoss n r M := by
    unfold Overlap.scaledLoss Excess.loss
    gcongr
  have hocc {a : ℕ} (ha : a ≤ M) : occMean n r a ≤ 8 * ((r:ℝ)-1)^a :=
    occMean_bound hr hn (ha.trans hM) (h₁ ha) ((h₂ ha).trans hu)
  have hnon (a : ℕ) : 0 ≤ occMean n r a := pairAvg_nonneg fun _ => Nat.cast_nonneg _
  have hl := loss_le_square (n := n) hr hik
  have ho := Overlap.expected_pairs_bound hr hn (hik.trans hM) (h₁ hik) ((h₂ hik).trans hu)
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hq : 0 ≤ (r:ℝ)-1 := by linarith
  have hi : i ≤ M := by omega
  have hk : k ≤ M := by omega
  refine (crossError_overlap hn (by omega) (hl.trans hz)).trans ?_
  calc
    _ ≤ ((M:ℝ)+1) * (12 * Overlap.scaledLoss n r M * ((r:ℝ)-1)^(i+k)) +
        6 * ((M:ℝ)^2/n) * (8 * ((r:ℝ)-1)^i) * (8 * ((r:ℝ)-1)^k) := by
      refine add_le_add (ho.trans ?_) ?_
      · have hpos := Overlap.scaledLoss_nonneg n r (i+k)
        exact mul_le_mul (add_le_add (Nat.cast_le.mpr hik) le_rfl)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h₂ hik) (by norm_num))
            (pow_nonneg hq _)) (by positivity) (by positivity)
      · exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num))
          (hocc hi) (hnon i) (by positivity)) (hocc hk) (hnon k) (by positivity)
    _ = (((M:ℝ)+1) * (12 * Overlap.scaledLoss n r M) + 384*((M:ℝ)^2/n)) *
          ((r:ℝ)-1)^(i+k) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (cost_bound hr n M) (pow_nonneg hq _)

theorem meanChange_rate {m : ℕ} (hr : 3 ≤ r) (hn : 0 < n) (hM : 2*m ≤ n)
    (hz : ((2*m:ℕ):ℝ)^2/n ≤ 1/2) (hu : Overlap.scaledLoss n r (2*m) ≤ 1/2)
    (i k : Fin (m+1)) :
    meanChange n r i k ≤ forceRate n r (2*m) * ((r:ℝ)-1)^(i.val+k.val) :=
  (meanChange_bound hn (by omega) i k).trans
    (crossError_bound hr hn hM hz hu (by omega))

end Virial.RandomMatching.Stein
