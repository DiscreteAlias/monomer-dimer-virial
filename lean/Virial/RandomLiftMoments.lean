import Virial.RandomLiftLoss

/-! Reducing an entire joint law to a first-moment vector and one
upper bound on the second factorial moment of the sum. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift
open Estimation Stein Forcing

variable {n r m : ℕ} {P : Law (Pairing n r)} {A : ℝ}

theorem exp_mono {X : Type} [Fintype X] (p : Law X) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    expectation p f ≤ expectation p g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.nonneg x)

def size (p : Pairing n r) (m : ℕ) := amount (counts p m)
def first (P : Law (Pairing n r)) (m : ℕ) := ∑ i : Fin m, mean P i
def second (P : Law (Pairing n r)) (m : ℕ) :=
  expectation P (fun p => size p m * (size p m - 1))
def penalty (n r m : ℕ) (A : ℝ) := 2 * (m * ((2*(m:ℝ)) * (base r A ^ (2*m) / n)))

theorem first_exact (hP : Blocks P A) (m : ℕ) :
    first P m = expectation P (fun p => size p m) := by
  simp only [first,mean_exact hP,expectation,size,amount,mul_sum]
  rw [sum_comm]

theorem forced_bound (hA : 0 ≤ A) (hb : ImageBound P A (2*m)) (hk : 2*m ≤ n)
    {i : Fin m} {w : Prescription n r} (hw : w ∈ words n r i) :
    expectation P (fun q =>
      if counts q m = death (counts (force w q) m) i then 0 else 1) ≤
    expectation P (fun q => size (force w q) m - 1) -
      expectation P (fun q => size q m) + penalty n r m A := by
  obtain ⟨p,s,hs,rfl⟩ := mem_circuitPatterns.mp hw
  change s ∈ circuits p (lengthOf i) at hs
  let L := fun q => ∑ j : Fin m, loss p s q j
  have hh : 2 * expectation P L ≤ penalty n r m A := by
    unfold expectation L
    simp only [mul_sum]
    conv_lhs => arg 2; rw [sum_comm]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
    simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,expectation] using
      sum_le_sum (s := univ) (fun j _ => loss_bound hA hb hk hs j)

  refine le_trans ?_ (add_le_add le_rfl hh)
  have he (q : Pairing n r) :
      (if counts q m = death (counts (force (word p s) q) m) i then (0:ℝ) else 1) ≤
        (size (force (word p s) q) m - 1) - size q m + 2*L q := by
    have ht : 0 < counts (force (word p s) q) m i :=
      card_pos.mpr ⟨s,forced_circuit hs q⟩
    have hv := mismatch _ _ _ (fun j => show 0 ≤ loss p s q j from
      sum_nonneg fun _ _ => Nat.cast_nonneg _) (survive hs q)
    rw [remove _ _ ht] at hv
    exact hv
  refine (exp_mono P he).trans_eq ?_
  simp only [expectation,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _



theorem bad_bound (hP : Blocks P A) (hA : 0 ≤ A) (hb : ImageBound P A (2*m)) (hk : 2*m ≤ n)
    (i : Fin m) :
    bad P i ≤ expectation P (fun p => (counts p m i:ℝ) * (size p m - 1)) -
      mean P i * first P m + mean P i * penalty n r m A := by
  rw [size_bias hP i (fun p => size p m - 1),first_exact hP,mean,sum_mul,sum_mul,
      ← sum_sub_distrib,← sum_add_distrib]
  refine sum_le_sum fun w hw => ?_
  rw [← mul_sub,← mul_add]
  exact mul_le_mul_of_nonneg_left (forced_bound hA hb hk hw) (nonneg P w)

theorem aggregate (hP : Blocks P A) (hA : 0 ≤ A) (hb : ImageBound P A (2*m)) (hk : 2*m ≤ n) :
    ∑ i : Fin m, bad P i ≤ second P m - first P m ^ 2 + first P m * penalty n r m A := by
  have he : (∑ i : Fin m, expectation P (fun p =>
      (counts p m i:ℝ) * (size p m - 1))) = second P m := by
    unfold expectation second
    rw [sum_comm]
    simp only [← mul_sum, ← sum_mul]
    rfl
  refine (sum_le_sum (s := univ) (fun i _ => bad_bound hP hA hb hk i)).trans_eq ?_
  rw [sum_add_distrib,sum_sub_distrib,he,← sum_mul,← sum_mul,sq]
  rfl

def drift (P : Law (Pairing n r)) (μ : Means) (m : ℕ) :=
  ∑ i : Fin m, |μ.rate i - mean P i|

def cost (P : Law (Pairing n r)) (μ : Means) (m : ℕ) (A : ℝ) :=
  2 * drift P μ m + 4 * (second P m - first P m ^ 2 + first P m * penalty n r m A)

theorem comparison_le (hP : Blocks P A) (hA : 0 ≤ A) (hb : ImageBound P A (2*m))
    (hk : 2*m ≤ n) (μ : Means) : comparison P μ m ≤ cost P μ m A := by
  rw [comparison,sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (aggregate hP hA hb hk) (by norm_num))

theorem inventory_bound (hP : Blocks P A) (hA : 0 ≤ A) (hb : ImageBound P A (2*m))
    (hk : 2*m ≤ n) (hs : simple P) (μ : Means) :
    NearLaw P (fun p => inventory p m) (productLaw μ m) (cost P μ m A) := by
  intro E
  have he : eventMass P ((fun p => inventory p m) ⁻¹' E) =
      eventMass P ((fun p => counts p m) ⁻¹' E) := by
    rw [eventMass,eventMass,tsum_fintype,tsum_fintype]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : P.mass p = 0
    · simp [Set.indicator,hp]
    · simp [Set.indicator,counts_eq (hs p hp)]
  rw [he]
  exact (poisson_bound hP μ m E).trans (comparison_le hP hA hb hk μ)


end Virial.RandomMatching.Inverse.Lift
