import Virial.RandomLiftForce

/-! Finite Poisson comparison for hidden-type pairings, with an error
term measured by forced cycles. No asymptotic independence is assumed. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift
open Estimation Stein Forcing

variable {n r m : ℕ} {A : ℝ} {P : Law (Pairing n r)}

def index (i : Fin m) : Fin (2*m+1) := ⟨2*(i.val+1),by omega⟩
def words (n r : ℕ) (i : Fin m) := circuitPatterns n r (2*m) (index i)
def counts (p : Pairing n r) (m : ℕ) : Fin m → ℕ :=
  fun i => (circuits p (2*(i.val+1))).card

theorem counts_eq {p : Pairing n r} (hp : SimplePair p) (m : ℕ) :
    counts p m = inventory p m := by
  funext i
  exact (Inventory.graphCycles_card hp _).symm

def mean (P : Law (Pairing n r)) (i : Fin m) := ∑ s ∈ words n r i, prob P s

theorem size_bias (hP : Blocks P A) (i : Fin m) (f : Pairing n r → ℝ) :
    expectation P (fun p => (counts p m i:ℝ) * f p) =
       ∑ s ∈ words n r i, prob P s * expectation P (fun p => f (force s p)) := by
  simp_rw [← force_condition hP]
  unfold expectation
  rw [sum_comm (s := words n r i)]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, words, realized_patterns,
    card_image_of_injective _ (word_injective p)]
  rfl

theorem mean_exact (hP : Blocks P A) (i : Fin m) :
    mean P i = expectation P (fun p => (counts p m i:ℝ)) := by
  simpa [expectation,total,mean] using (size_bias hP i (fun _ => 1)).symm

def bad (P : Law (Pairing n r)) (i : Fin m) :=
  ∑ s ∈ words n r i, prob P s * expectation P (fun p =>
    if counts p m = death (counts (force s p) m) i then 0 else 1)

theorem correction (hP : Blocks P A) (i : Fin m) (f : Counts (Fin m) → ℝ)
    (hf : ∀ x, |f x| ≤ 2) :
    |expectation P (fun p => mean P i * f (counts p m) -
      (counts p m i:ℝ) * f (death (counts p m) i))| ≤ 4 * bad P i := by
  have h₁ : expectation P (fun p => mean P i * f (counts p m) -
      (counts p m i:ℝ) * f (death (counts p m) i)) =
      mean P i * expectation P (fun p => f (counts p m)) -
      expectation P (fun p => (counts p m i:ℝ) * f (death (counts p m) i)) := by
    simp only [expectation,mul_sub,sum_sub_distrib,mul_sum]
    congr 1
    exact sum_congr rfl fun p _ => mul_left_comm _ _ _
  rw [h₁, size_bias hP i (fun p => f (death (counts p m) i)),mean,sum_mul,← sum_sub_distrib,
    bad,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun s _ => ?_
  rw [← mul_sub, abs_mul,abs_of_nonneg (nonneg P s),mul_left_comm (4:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (nonneg P s)
  rw [expectation,expectation,expectation,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun p _ => ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (P.nonneg p), mul_left_comm (4:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (P.nonneg p)
  split
  · next he => rw [he,sub_self,abs_zero,mul_zero]
  · rw [mul_one]
    exact (abs_sub _ _).trans (by linarith [hf (counts p m), hf (death (counts (force s p) m) i)])


theorem exp_eq {X : Type} [Fintype X] (p : Law X) (B : Set X) :
    eventMass p B = expectation p (fun x => if x ∈ B then 1 else 0) := by
  rw [eventMass,tsum_fintype,expectation]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ B <;> simp [Set.indicator,h]

theorem exp_bound {X : Type} [Fintype X] (p : Law X) (f : X → ℝ)
    (hf : ∀ x, |f x| ≤ 2) : |expectation p f| ≤ 2 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (sum_le_sum (g := fun x => p.mass x * 2) ?_) ?_
  · intro x _
    rw [abs_mul,abs_of_nonneg (p.nonneg x)]
    exact mul_le_mul_of_nonneg_left (hf x) (p.nonneg x)
  · rw [← sum_mul, total,one_mul]

theorem coordinate (hP : Blocks P A) (μ : Means) (S : Finset (Counts (Fin m))) (i : Fin m) :
    let a := fun j : Fin m => μ.rate j.val
    let f := Flow.test a S i
    |expectation P (fun p => a i * f (counts p m) - (counts p m i:ℝ) *
      f (death (counts p m) i))| ≤ 2 * |μ.rate i - mean P i| + 4 * bad P i := by
  intro a f
  have hf : ∀ x, |f x| ≤ 2 := Flow.test_bound (fun j => μ.nonneg j.val) S i
  have he : expectation P (fun p => a i * f (counts p m) - (counts p m i:ℝ) *
      f (death (counts p m) i)) =
      (a i - mean P i)*expectation P (fun p => f (counts p m)) +
      expectation P (fun p => mean P i * f (counts p m) - (counts p m i:ℝ) *
        f (death (counts p m) i)) := by
    simp only [expectation,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ (correction hP i f hf))
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (exp_bound P _ (fun _ => hf _)) (abs_nonneg _)

def comparison (P : Law (Pairing n r)) (μ : Means) (m : ℕ) : ℝ :=
  ∑ i : Fin m, (2 * |μ.rate i - mean P i| + 4 * bad P i)

theorem finite_bound (hP : Blocks P A) (μ : Means) (S : Finset (Counts (Fin m))) :
    |eventMass P {p | counts p m ∈ S} - ∑ y ∈ S, (productLaw μ m).mass y| ≤
    comparison P μ m := by
  let a := fun i : Fin m => μ.rate i
  let f := fun i (p : Pairing n r) => a i * Flow.test a S i (counts p m) -
    (counts p m i:ℝ) * Flow.test a S i (death (counts p m) i)
  have h (p : Pairing n r) : ∑ i, f i p =
      (∑ y ∈ S, (productLaw μ m).mass y) - (if counts p m ∈ S then 1 else 0) :=
    (Flow.interpolation a S (counts p m)).symm
  have he : (∑ i, expectation P (f i)) = (∑ y ∈ S, (productLaw μ m).mass y) -
      eventMass P {p | counts p m ∈ S} := by
    simp only [exp_eq,expectation,Set.mem_setOf_eq]
    rw [sum_comm]
    simp only [← mul_sum,h,mul_sub,sum_sub_distrib,← sum_mul,total,one_mul]
    congr 1
    exact sum_congr rfl fun x _ => by split_ifs <;> rfl
  rw [abs_sub_comm, ← he]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => coordinate hP μ S i)

theorem poisson_bound (hP : Blocks P A) (μ : Means) (m : ℕ) :
    NearLaw P (fun p => counts p m) (productLaw μ m) (comparison P μ m) := by
  intro E
  let Z := univ.image (fun p : Pairing n r => counts p m)
  have ht : Tendsto (fun S : Finset (Fin m → ℕ) =>
      ∑ x ∈ S, E.indicator (productLaw μ m).mass x) atTop
      (𝓝 (eventMass (productLaw μ m) E)) := eventMass_hasSum _ _
  refine le_of_tendsto ((tendsto_const_nhds.sub ht).abs) ?_
  filter_upwards [eventually_ge_atTop Z] with S hS
  have he : ((fun p : Pairing n r => counts p m) ⁻¹' E) =
      {p | counts p m ∈ S.filter (· ∈ E)} := by
    ext p
    simp [show counts p m ∈ S from hS (mem_image_of_mem _ (mem_univ p))]
  rw [he]
  simp only [Set.indicator, ← sum_filter]
  exact finite_bound hP μ _

end Virial.RandomMatching.Inverse.Lift
