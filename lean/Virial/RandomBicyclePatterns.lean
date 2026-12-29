import Virial.RandomBicycleMoment
import Virial.RandomBicycleCompletion

/-!
# Sufficient single-pattern hypotheses for the variance estimate

The hypotheses here concern enumeration, not control of the signed
critical sum. Each signed term may have a relative finite-size error.
The exact leading terms are summed by lengths with the cycle denominators
still present. The analysis converts these sums into completions.
-/
noncomputable section
open Finset
namespace Virial.RandomMatching.Bicycle
open Inverse.Estimation Inverse.Lift

variable {n : ℕ} {ι : Type*} {r B A N M x y z : ℝ} {e : ℕ}

/-- A finite list of exact and leading pattern weights. The budget M
absorbs the polynomial factors in their absolute cost and relative error. -/
structure Patterns (N M z x y : ℝ) where
  size : ℕ
  actual : ℕ → ℝ
  leading : ℕ → ℝ
  D : ℝ
  large : 1 ≤ D
  sum_actual : x = ∑ i ∈ range size, actual i
  sum_leading : y = ∑ i ∈ range size, leading i
  local_error : ∀ i ∈ range size, |actual i - leading i| ≤ D/N * |leading i|
  mass : D * (∑ i ∈ range size, |leading i|) ≤ M*z

theorem Patterns.bounds (H : Patterns N M z x y) (hn : 0 ≤ N) :
    |y| ≤ M*z ∧ |x-y| ≤ M*z/N := by
  rw [H.sum_actual,H.sum_leading]
  have hd := H.large
  constructor
  · exact (abs_sum_le_sum_abs _ _).trans
      ((le_mul_of_one_le_left (by positivity) hd).trans H.mass)
  · refine (relative_error _ _ _ (by positivity) H.local_error le_rfl).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right H.mass hn

def byLengths (F : Completion r B) (K L : ℕ → ℝ) (t h : ℕ) :=
  ∑ p ∈ range (t+1), ∑ q ∈ range (t+1),
    K p * L q * blockWeight t h F.routes F.includeThird p q

structure Paths (G : Grouping ι r B) where
  K : ℕ → ι → ℕ → ℝ
  L : ℕ → ι → ℕ → ℝ
  U : ℕ → ι → ℕ → ℝ
  V : ℕ → ι → ℕ → ℝ
  left : ∀ h ∈ G.sizes, ∀ i ∈ G.marks h, Realizes (G.first h i) (K h i) (L h i)
  right : ∀ h ∈ G.sizes, ∀ i ∈ G.marks h, Realizes (G.second h i) (U h i) (V h i)

def Paths.sum {G : Grouping ι r B} (H : Paths G) (t : ℕ) (N : ℝ) :=
  (∑ h ∈ G.sizes, ∑ i ∈ G.marks h, G.w h i *
    (byLengths (G.first h i) (H.K h i) (H.L h i) t h *
     byLengths (G.second h i) (H.U h i) (H.V h i) t h)) / N^2

theorem Paths.exact_sum {G : Grouping ι r B} (H : Paths G) (t : ℕ) (N : ℝ) :
    H.sum t N = G.leading t N := by
  unfold Paths.sum Grouping.leading overlapSum
  congr 1
  refine sum_congr rfl fun h hh => sum_congr rfl fun i hi => ?_
  rw [completion_identity (H.left h hh i hi),completion_identity (H.right h hh i hi)]
  rfl

def oneCost (t : ℕ) (N : ℝ) := (8:ℝ)^t/N

def sparse (t : ℕ) (N : ℝ) := oneCost t N + (oneCost t N)^2/N

/-- The disjoint leading sum must be the square of the same ideal mean.
The diagonal and pairs of excess at least three use unsigned counts. -/
structure Enumeration (ι : Type*) (P : Law (Pairing n 9)) (t : ℕ)
    (N M r A B : ℝ) (e : ℕ) where
  mean : ℝ
  group : Grouping ι r B
  paths : Paths group
  common : group.cost A e
  count_bound : expectation P (count t) ≤ M * sparse t N
  single : Patterns N M (oneCost t N) (expectation P (statistic t)) mean
  disjoint : Patterns N M ((oneCost t N)^2)
    (expectation P (fun p => cross t p (apart p))) (mean^2)
  marked : Patterns N M ((oneCost t N)^2)
    (expectation P (fun p => cross t p (critical p))) (paths.sum t N)

theorem variance_estimate {P : Law (Pairing n 9)} {t : ℕ} (H : Enumeration ι P t N M r A B e)
    (hn : 0 ≤ N) (hm : 0 ≤ M) (hr : 6 ≤ r) (hb : 1 ≤ B) (ha : 0 ≤ A) :
    variance P t ≤ (M * polyWeight t ^ 2 + 2*M^2 + 2*M) * sparse t N +
      overlapConstant A B e * ((t+1:ℝ)*r^t/N)^2 := by
  obtain ⟨h1,h2⟩ := H.single.bounds hn
  have h3 := (H.disjoint.bounds hn).2
  have h4 := (H.marked.bounds hn).2
  rw [H.paths.exact_sum] at h4
  refine (variance_reduction P t N H.mean H.group hr hb ha H.common h2 h3 h4).trans
    (add_le_add ?_ le_rfl)
  have hz : 0 ≤ oneCost t N := by unfold oneCost; positivity
  have h5 := mul_le_mul_of_nonneg_right H.count_bound (sq_nonneg (polyWeight t))
  have h6 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ M * oneCost t N / N by positivity)
  unfold sparse at h5 ⊢
  simp only [div_eq_mul_inv] at h5 h6 ⊢
  linarith only [h5,h6,mul_nonneg (sq_nonneg M) hz,mul_nonneg hm hz]

end Virial.RandomMatching.Bicycle
