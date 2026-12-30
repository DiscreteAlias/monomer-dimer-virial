import Virial.RandomConnectedBalance

/-!
# A signed lattice Taylor bound

The forward differences are only assumed bounded on the nonnegative
orthant. Both directions of each coordinate are allowed in the jump.
In particular a backward step may use its own diagonal second difference.
-/
noncomputable section
open Finset
namespace Virial.RandomMatching.Connected

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def bump (x : ι → ℕ) (i : ι) : ι → ℕ := fun j => x j + if i = j then 1 else 0

def diff (f : (ι → ℕ) → ℝ) (i : ι) (x : ι → ℕ) : ℝ :=
  f (bump x i) - f x

def linearCost (c : ι → ℝ) (x : ι → ℕ) : ℝ := ∑ i, (x i : ℝ) * c i

def spanCost (c : ι → ℝ) (x y : ι → ℕ) : ℝ :=
  linearCost c (x ⊔ y) - linearCost c (x ⊓ y)

theorem bump_cost (c : ι → ℝ) (x : ι → ℕ) (i : ι) :
    linearCost c (bump x i) = linearCost c x + c i := by
  simp [linearCost, bump, add_mul, ite_mul, sum_add_distrib]

omit [DecidableEq ι] in
theorem spanCost_sum (c : ι → ℝ) (x y : ι → ℕ) :
    spanCost c x y = ∑ i, |(y i : ℝ) - x i| * c i := by
  unfold spanCost linearCost
  rw [← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i _
  change (↑(max (x i) (y i)) : ℝ) * _ - (↑(min (x i) (y i)) : ℝ) * _ = _
  rw [← sub_mul]
  rcases le_total (x i) (y i) with h|h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [max_eq_left h, min_eq_right h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

private theorem rise (f : (ι → ℕ) → ℝ) (c : ι → ℝ) (x y : ι → ℕ)
    (hxy : x ≤ y) (h : ∀ z i, x ≤ z → bump z i ≤ y → |diff f i z| ≤ c i) :
    |f y - f x| ≤ linearCost c y - linearCost c x := by
  have hs : ∑ i, x i ≤ ∑ i, y i := sum_le_sum fun i _ => hxy i
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hs
  clear hs
  induction k generalizing x with
  | zero =>
    by_cases he : x = y
    · simp [he]
    have hex : ∃ i, x i < y i := by
      by_contra! hn
      exact he (le_antisymm hxy hn)
    obtain ⟨i,hi⟩ := hex
    have ht : ∑ j, x j < ∑ j, y j :=
      sum_lt_sum (fun j _ => hxy j) ⟨i,mem_univ i,hi⟩
    omega
  | succ k ih =>
    have hex : ∃ i, x i < y i := by
      by_contra! hn
      have he := le_antisymm hxy hn
      subst x
      omega
    obtain ⟨i,hi⟩ := hex
    have ha : x ≤ bump x i := by intro j; simp [bump]
    have hb : bump x i ≤ y := by
      intro j
      by_cases hij : i = j
      · subst j; simpa [bump] using Nat.succ_le_of_lt hi
      · simpa [bump,hij] using hxy j
    have hc : ∑ j, bump x i j = (∑ j, x j) + 1 := by
      simp [bump,sum_add_distrib]
    have ht := ih (bump x i) hb
      (fun z j hz => h z j (ha.trans hz)) (by omega)
    refine (abs_sub_le (f y) (f (bump x i)) (f x)).trans ?_
    refine (add_le_add ht (h x i le_rfl hb)).trans_eq ?_
    rw [bump_cost]
    ring

theorem box_bound (f : (ι → ℕ) → ℝ) (c : ι → ℝ) (x y : ι → ℕ)
    (h : ∀ z i, x ⊓ y ≤ z → z ≤ x ⊔ y → |diff f i z| ≤ c i) :
    |f y - f x| ≤ spanCost c x y := by
  have ha : ∀ (z : ι → ℕ) i, z ≤ bump z i := by intro z i j; simp [bump]
  have hx := rise f c (x ⊓ y) x inf_le_left
    (fun z i hz hzi => h z i hz ((ha z i).trans (hzi.trans le_sup_left)))
  have hy := rise f c (x ⊓ y) y inf_le_right
    (fun z i hz hzi => h z i hz ((ha z i).trans (hzi.trans le_sup_right)))
  have he : linearCost c x + linearCost c y =
      linearCost c (x ⊔ y) + linearCost c (x ⊓ y) := by
    unfold linearCost
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i _
    rcases le_total (x i) (y i) with hi|hi
    · simp [Pi.sup_apply, Pi.inf_apply, sup_eq_right.mpr hi, inf_eq_left.mpr hi, add_comm]
    · simp [Pi.sup_apply, Pi.inf_apply, sup_eq_left.mpr hi, inf_eq_right.mpr hi]
  rw [abs_sub_comm (f x)] at hx
  refine (abs_sub_le (f y) (f (x ⊓ y)) (f x)).trans ((add_le_add hy hx).trans_eq ?_)
  unfold spanCost
  linarith

theorem signed_taylor (f : (ι → ℕ) → ℝ) (c : ι → ℝ) (x y : ι → ℕ)
    (hc : ∀ i, 0 ≤ c i) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ z i j, |diff (diff f i) j z| ≤ B * c i * c j) :
    |f y - f x - ∑ i, ((y i : ℝ) - x i) * diff f i x| ≤ B * (spanCost c x y)^2 := by
  let a := fun i => diff f i x
  let F := fun z => f z - linearCost a z
  have hu : ∀ z i, x ⊓ y ≤ z → z ≤ x ⊔ y →
      |diff F i z| ≤ B * spanCost c x y * c i := by
    intro z i hlo hhi
    have ht := box_bound (diff f i) (fun j => B * c i * c j) x z (fun w j _ _ => h w i j)
    have he : diff F i z = diff f i z - diff f i x := by
      change (f (bump z i) - linearCost a (bump z i)) - (f z - linearCost a z) = _
      rw [bump_cost]
      change _ - _ - _ = f (bump z i) - f z - a i
      ring
    rw [he]
    refine ht.trans ?_
    rw [spanCost_sum, spanCost_sum, mul_right_comm B, mul_sum]
    refine sum_le_sum ?_
    intro j _
    have h1 : min (x j) (y j) ≤ z j := hlo j
    have h2 : z j ≤ max (x j) (y j) := hhi j
    have hl : |(z j : ℝ) - x j| ≤ |(y j : ℝ) - x j| := by
      rw [abs_le]
      have hx : (x j : ℝ) - |(y j : ℝ) - x j| ≤ (min (x j) (y j) : ℕ) := by
        rw [Nat.cast_min, le_min_iff]
        constructor <;> linarith [abs_nonneg ((y j : ℝ) - x j), neg_le_abs ((y j : ℝ) - x j)]
      have hy : (max (x j) (y j) : ℕ) ≤ (x j : ℝ) + |(y j : ℝ) - x j| := by
        rw [Nat.cast_max, max_le_iff]
        constructor <;> linarith [abs_nonneg ((y j : ℝ) - x j), le_abs_self ((y j : ℝ) - x j)]
      constructor <;> linarith [hx.trans (Nat.cast_le.mpr h1), (Nat.cast_le.mpr h2).trans hy]
    refine (mul_le_mul_of_nonneg_right hl (mul_nonneg (mul_nonneg hB (hc i)) (hc j))).trans_eq ?_
    ring
  have ht := box_bound F (fun i => B * spanCost c x y * c i) x y hu
  have he : F y - F x = f y - f x - ∑ i, ((y i : ℝ) - x i) * diff f i x := by
    simp only [F,linearCost,a,sub_mul,sum_sub_distrib]
    ring
  rw [he,spanCost_sum] at ht
  refine ht.trans_eq ?_
  rw [sq, ← mul_assoc, spanCost_sum]
  conv_rhs => rw [mul_sum]
  refine sum_congr rfl ?_
  intro i _
  ring

/-- Average over all prescribed jumps before taking the absolute value of
the linear part. The weights need not sum to one. -/
theorem regression_bound {Θ : Type} [Fintype Θ]
    (p : Θ → ℝ) (hp : ∀ t, 0 ≤ p t)
    (f : (ι → ℕ) → ℝ) (c : ι → ℝ) (x : ι → ℕ) (y : Θ → ι → ℕ)
    (hc : ∀ i, 0 ≤ c i) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ z i j, |diff (diff f i) j z| ≤ B * c i * c j) :
    |(∑ t, p t * (f (y t) - f x)) -
      ∑ i, (∑ t, p t * ((y t i : ℝ) - x i)) * diff f i x| ≤
      B * ∑ t, p t * (spanCost c x (y t))^2 := by
  simp only [sum_mul]
  rw [sum_comm (f := fun i t => p t * ((y t i : ℝ) - x i) * diff f i x),
    ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro t _
  have ht := mul_le_mul_of_nonneg_left (signed_taylor f c x (y t) hc hB h) (hp t)
  rw [← abs_of_nonneg (hp t), ← abs_mul] at ht
  simp only [abs_of_nonneg (hp t)] at ht
  refine le_trans (le_of_eq ?_) (ht.trans_eq (by ring))
  congr 1
  simp only [mul_sub, sub_mul, mul_sum, mul_assoc, sum_sub_distrib]

/-- An unnormalized size-bias identity. The hypothesis equates each
planted mean, with its shift restored, to the mean on that occurrence.
The right side is a covariance less the diagonal correction. -/
theorem signed_mean {Ω Θ : Type} [Fintype Ω] [Fintype Θ]
    (q : Ω → ℝ) (p : Θ → ℝ) (occ : Θ → Ω → ℝ)
    (v : Ω → ℝ) (y : Ω → Θ → ℝ) (shift : ℝ)
    (hq : ∑ o, q o = 1)
    (h : ∀ t, p t * (∑ o, q o * (y o t + shift)) =
      ∑ o, q o * (occ t o * v o)) :
    (∑ o, q o * ∑ t, p t * (y o t - v o)) =
      (∑ o, q o * ((∑ t, occ t o) * v o)) -
      (∑ t, p t) * (∑ o, q o * v o) - (∑ t, p t) * shift := by
  have hs (t : Θ) : (∑ o, q o * (p t * (y o t - v o))) =
      (∑ o, q o * (occ t o * v o)) - p t * (∑ o, q o * v o) - p t * shift := by
    rw [← h t]
    calc
      _ = p t * (∑ o, q o * (y o t + shift)) -
          p t * (∑ o, q o * v o) - p t * shift * (∑ o, q o) := by
            simp only [mul_sum, ← sum_sub_distrib]
            refine sum_congr rfl ?_
            intro o _
            ring
      _ = _ := by rw [hq, mul_one]
  calc
    _ = ∑ t, ∑ o, q o * (p t * (y o t - v o)) := by
      simp only [mul_sum]
      rw [sum_comm]
    _ = (∑ t, ∑ o, q o * (occ t o * v o)) -
        (∑ t, p t) * (∑ o, q o * v o) - (∑ t, p t) * shift := by
      simp_rw [hs]
      simp only [sum_sub_distrib, sum_mul]
    _ = _ := by
      rw [sum_comm]
      simp only [sum_mul, mul_sum]

end Virial.RandomMatching.Connected
