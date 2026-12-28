import Virial.RandomForcing
import Virial.RandomLogTransfer

/-!
# A finite multivariate Stein comparison for prescribed pairings

Each coordinate counts occurrences of a finite family of lists of prescribed
stub pairs. The analytic Stein solution and its second difference estimates
are inputs, as are bounds on the changes in the counts after forcing one
list. The coordinate path, size bias, averaging and total variation comparison
are finite arguments. In the cycle application each unoriented cycle must
be listed once.
-/

noncomputable section
open Finset
open scoped Classical

namespace Virial.RandomMatching.Stein

variable {ι : Type*}

abbrev Counts (ι : Type*) := ι → ℕ

section Path

variable [DecidableEq ι]

def putAt (x : Counts ι) (k : ι) (a : ℕ) : Counts ι :=
  fun j => if j = k then a else x j

def birth (x : Counts ι) (k : ι) : Counts ι := putAt x k (x k + 1)
def death (x : Counts ι) (k : ι) : Counts ι := putAt x k (x k - 1)

private theorem putAt_self (x : Counts ι) (k : ι) : putAt x k (x k) = x := by
  funext j
  by_cases h : j = k <;> simp [putAt, h]

private theorem birth_putAt (x : Counts ι) (k : ι) (a : ℕ) :
    birth (putAt x k a) k = putAt x k (a+1) := by
  funext j
  by_cases h : j = k <;> simp [birth, putAt, h]

private theorem one_coordinate (g : Counts ι → ℝ) (B : ι → ℝ)
    (hb : ∀ k x, |g (birth x k) - g x| ≤ B k)
    (x : Counts ι) (k : ι) (a b : ℕ) :
    |g (putAt x k a) - g (putAt x k b)| ≤ B k * |(a : ℝ) - b| := by
  have steps (u d : ℕ) :
      |g (putAt x k (u+d)) - g (putAt x k u)| ≤ B k * (d : ℝ) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have h := hb k (putAt x k (u+d))
      rw [birth_putAt] at h
      calc
        _ ≤ |g (putAt x k (u+d+1)) - g (putAt x k (u+d))| +
            |g (putAt x k (u+d)) - g (putAt x k u)| := abs_sub_le _ _ _
        _ ≤ B k + B k * (d : ℝ) := add_le_add h ih
        _ = _ := by rw [Nat.cast_succ]; ring
  have up (u v : ℕ) (h : u ≤ v) :
      |g (putAt x k v) - g (putAt x k u)| ≤ B k * |(v : ℝ) - u| := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.cast_add, add_sub_cancel_left,
      abs_of_nonneg (show 0 ≤ (d : ℝ) from Nat.cast_nonneg d)]
    exact steps u d
  rcases le_total b a with h | h
  · exact up b a h
  · rw [abs_sub_comm (g (putAt x k a)) (g (putAt x k b)), abs_sub_comm (a : ℝ) (b : ℝ)]
    exact up a b h

private theorem path_on (g : Counts ι → ℝ) (B : ι → ℝ)
    (hb : ∀ k x, |g (birth x k) - g x| ≤ B k)
    (y : Counts ι) (s : Finset ι) :
    ∀ x : Counts ι, (∀ j, j ∉ s → x j = y j) →
      |g x - g y| ≤ ∑ j ∈ s, B j * |(x j : ℝ) - y j| := by
  induction s using Finset.induction_on with
  | empty =>
    intro x h
    have he : x = y := funext fun j => h j (by simp)
    simp [he]
  | @insert k s hk ih =>
    intro x h
    let z := putAt x k (y k)
    have hz (j : ι) (hj : j ∉ s) : z j = y j := by
      by_cases hjk : j = k
      · simp [z, putAt, hjk]
      · have hx := h j (by simp [hjk, hj])
        simp [z, putAt, hjk, hx]
    have hstep : |g x - g z| ≤ B k * |(x k : ℝ) - y k| := by
      have ht := one_coordinate g B hb x k (x k) (y k)
      rw [putAt_self] at ht
      exact ht
    have hsum : (∑ j ∈ s, B j * |(z j : ℝ) - y j|) =
        ∑ j ∈ s, B j * |(x j : ℝ) - y j| := by
      refine sum_congr rfl fun j hj => ?_
      have hjk : j ≠ k := by intro e; exact hk (e ▸ hj)
      simp [z, putAt, hjk]
    calc
      _ ≤ |g x - g z| + |g z - g y| := abs_sub_le _ _ _
      _ ≤ B k * |(x k : ℝ) - y k| + ∑ j ∈ s, B j * |(z j : ℝ) - y j| :=
        add_le_add hstep (ih z hz)
      _ = _ := by rw [sum_insert hk, hsum]

/-- A path in the nonnegative lattice changes each coordinate exactly as
many times as required. No independence of the coordinates is needed. -/
theorem coordinate_path [Fintype ι] (g : Counts ι → ℝ) (B : ι → ℝ)
    (hb : ∀ k x, |g (birth x k) - g x| ≤ B k) (x y : Counts ι) :
    |g x - g y| ≤ ∑ k, B k * |(x k : ℝ) - y k| :=
  path_on g B hb y univ x (fun j hj => (hj (mem_univ j)).elim)

def grad (f : Counts ι → ℝ) (i : ι) (x : Counts ι) : ℝ :=
  f (birth x i) - f x

def Smooth (f : Counts ι → ℝ) (B : ι → ι → ℝ) : Prop :=
  ∀ i k x, |grad f i (birth x k) - grad f i x| ≤ B i k

/-- The death term at a zero coordinate vanishes because of its multiplier. -/
def generator [Fintype ι] (μ : ι → ℝ) (f : Counts ι → ℝ) (x : Counts ι) : ℝ :=
  ∑ i, (μ i * grad f i x - (x i : ℝ) * grad f i (death x i))

end Path

abbrev Prescription (n r : ℕ) := List ((Fin n × Fin r) × (Fin n × Fin r))
abbrev Patterns (n r : ℕ) (ι : Type*) := ι → Finset (Prescription n r)

variable {n r : ℕ}

def counts (G : Patterns n r ι) (p : Pairing n r) : Counts ι :=
  fun i => ∑ s ∈ G i, if Forcing.Fits s p then 1 else 0

def means (G : Patterns n r ι) (i : ι) : ℝ :=
  ∑ s ∈ G i, pairingFraction n r (Forcing.Fits s)

private theorem prob_nonneg (s : Prescription n r) :
    0 ≤ pairingFraction n r (Forcing.Fits s) := by
  unfold pairingFraction
  exact div_nonneg (Nat.cast_nonneg _) (pairCard_pos n r).le

private theorem abs_avg (f : Pairing n r → ℝ) :
    |pairAvg f| ≤ pairAvg (fun p => |f p|) := by
  unfold pairAvg
  rw [abs_div, abs_of_pos (pairCard_pos n r)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (pairCard_pos n r).le

/-- Expand one count as a sum of occurrence indicators, then force the
corresponding prescriptions on an unconditioned pairing. -/
theorem count_size_bias (G : Patterns n r ι) (i : ι) (g : Pairing n r → ℝ) :
    pairAvg (fun p => (counts G p i : ℝ) * g p) =
      ∑ s ∈ G i, pairingFraction n r (Forcing.Fits s) *
        pairAvg (fun p => g (Forcing.force s p)) := by
  have h (p : Pairing n r) : (counts G p i : ℝ) * g p =
      ∑ s ∈ G i, if Forcing.Fits s p then g p else 0 := by
    unfold counts
    rw [Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : Forcing.Fits s p <;> simp [hs]
  simp_rw [h]
  rw [pairAvg_sum (G i) (fun s (p : Pairing n r) => if Forcing.Fits s p then g p else 0)]
  exact sum_congr rfl fun s _ => Forcing.pairing_size_bias s g

theorem count_mean (G : Patterns n r ι) (i : ι) :
    pairAvg (fun p => (counts G p i : ℝ)) = means G i := by
  simpa only [means, pairAvg_const, mul_one] using count_size_bias G i (fun _ => 1)

variable [DecidableEq ι]

/-- The comparison vector has the prescribed occurrence removed once. -/
def moved (G : Patterns n r ι) (i : ι) (s : Prescription n r) (p : Pairing n r) :
    Counts ι :=
  death (counts G (Forcing.force s p)) i

def Discrepancies (G : Patterns n r ι) (D : ι → ι → ℝ) : Prop :=
  ∀ i, ∀ s ∈ G i, ∀ k,
    pairAvg (fun p => |(counts G p k : ℝ) - moved G i s p k|) ≤ D i k

variable [Fintype ι]

/-- Exact cancellation of birth and death terms after averaging. -/
theorem generator_avg (G : Patterns n r ι) (f : Counts ι → ℝ) :
    pairAvg (fun p => generator (means G) f (counts G p)) =
      ∑ i, ∑ s ∈ G i, pairingFraction n r (Forcing.Fits s) *
        pairAvg (fun p => grad f i (counts G p) - grad f i (moved G i s p)) := by
  unfold generator
  rw [pairAvg_sum univ (fun i (p : Pairing n r) =>
    means G i * grad f i (counts G p) -
      (counts G p i : ℝ) * grad f i (death (counts G p) i))]
  refine sum_congr rfl fun i _ => ?_
  rw [pairAvg_sub, pairAvg_mul, count_size_bias G i
    (fun p => grad f i (death (counts G p) i))]
  rw [means, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  unfold moved
  rw [pairAvg_sub, mul_sub]

private theorem grad_bound (G : Patterns n r ι) (f : Counts ι → ℝ)
    (B D : ι → ι → ℝ) (hb : Smooth f B) (hd : Discrepancies G D)
    (i : ι) (s : Prescription n r) (hs : s ∈ G i) :
    |pairAvg (fun p => grad f i (counts G p) - grad f i (moved G i s p))| ≤
      ∑ k, B i k * D i k := by
  refine (abs_avg _).trans ?_
  calc
    _ ≤ pairAvg (fun p => ∑ k, B i k * |(counts G p k : ℝ) - moved G i s p k|) :=
      pairAvg_mono fun p =>
        coordinate_path (grad f i) (B i) (hb i) (counts G p) (moved G i s p)
    _ ≤ _ := by
      rw [pairAvg_sum univ (fun k (p : Pairing n r) =>
        B i k * |(counts G p k : ℝ) - moved G i s p k|)]
      refine sum_le_sum fun k _ => ?_
      rw [pairAvg_mul]
      have hpos : 0 ≤ B i k := (abs_nonneg _).trans (hb i k (fun _ => 0))
      exact mul_le_mul_of_nonneg_left (hd i s hs k) hpos

/-- Each occurrence contributes its own probability times its discrepancy cost. -/
theorem generator_bound (G : Patterns n r ι) (f : Counts ι → ℝ)
    (B D : ι → ι → ℝ) (hb : Smooth f B) (hd : Discrepancies G D) :
    |pairAvg (fun p => generator (means G) f (counts G p))| ≤
      ∑ i, means G i * ∑ k, B i k * D i k := by
  rw [generator_avg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun i _ => ?_
  rw [means, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun s hs => ?_
  rw [abs_mul, abs_of_nonneg (prob_nonneg s)]
  exact mul_le_mul_of_nonneg_left (grad_bound G f B D hb hd i s hs) (prob_nonneg s)

def countLaw (G : Patterns n r ι) (A : Set (Counts ι)) : ℝ :=
  pairAvg (fun p => if counts G p ∈ A then 1 else 0)

/-- Analytic input for all event tests. The intended target is the product
of the Poisson laws with the exact finite means. -/
def Solutions (G : Patterns n r ι) (ν : Set (Counts ι) → ℝ) (B : ι → ι → ℝ) : Prop :=
  ∀ A : Set (Counts ι), ∃ f : Counts ι → ℝ, Smooth f B ∧
    ∀ x, (if x ∈ A then (1 : ℝ) else 0) - ν A = generator (means G) f x

theorem event_bound (G : Patterns n r ι) (ν : Set (Counts ι) → ℝ)
    (B D : ι → ι → ℝ) (hsol : Solutions G ν B) (hd : Discrepancies G D)
    (A : Set (Counts ι)) :
    |countLaw G A - ν A| ≤ ∑ i, means G i * ∑ k, B i k * D i k := by
  obtain ⟨f, hb, hf⟩ := hsol A
  have h : countLaw G A - ν A = pairAvg (fun p => generator (means G) f (counts G p)) := by
    calc
      _ = pairAvg (fun p => (if counts G p ∈ A then (1 : ℝ) else 0) - ν A) := by
        unfold countLaw
        rw [pairAvg_sub, pairAvg_const]
      _ = _ := congrArg pairAvg (funext fun p => hf (counts G p))
  rw [h]
  exact generator_bound G f B D hb hd

/-- Total variation in the supremum-over-events convention. -/
def tv (P Q : Set (Counts ι) → ℝ) : ℝ :=
  sSup (Set.range (fun A => |P A - Q A|))

theorem tv_bound (G : Patterns n r ι) (ν : Set (Counts ι) → ℝ)
    (B D : ι → ι → ℝ) (hsol : Solutions G ν B) (hd : Discrepancies G D) :
    tv (countLaw G) ν ≤ ∑ i, means G i * ∑ k, B i k * D i k := by
  unfold tv
  refine csSup_le ?_ ?_
  · exact ⟨_, ∅, rfl⟩
  · rintro _ ⟨A, rfl⟩
    exact event_bound G ν B D hsol hd A

/-- For cycles one uses weights proportional to the square root of the
length times the exponential factor q raised to half the length. -/
theorem tv_weighted (G : Patterns n r ι) (ν : Set (Counts ι) → ℝ)
    (B D : ι → ι → ℝ) (hsol : Solutions G ν B) (hd : Discrepancies G D)
    (R : ℝ) (w : ι → ℝ)
    (hw : ∀ i k, means G i * (B i k * D i k) ≤ R * (w i * w k)) :
    tv (countLaw G) ν ≤ R * (∑ i, w i)^2 := by
  refine (tv_bound G ν B D hsol hd).trans ?_
  calc
    _ = ∑ i, ∑ k, means G i * (B i k * D i k) := by simp only [mul_sum]
    _ ≤ ∑ i, ∑ k, R * (w i * w k) :=
      sum_le_sum fun i _ => sum_le_sum fun k _ => hw i k
    _ = _ := by
      rw [sq, sum_mul, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, mul_sum]

private theorem sqrt_product (x y a b H L : ℝ) (hx : 0 < x) (hy : 0 < y) :
    x * (H / (Real.sqrt x * Real.sqrt y) * (L * (a * (b * y)))) =
      (H * L) * ((a * Real.sqrt x) * (b * Real.sqrt y)) := by
  have hx' : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hy' : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  calc
    _ = (Real.sqrt x)^2 *
        (H / (Real.sqrt x * Real.sqrt y) * (L * (a * (b * (Real.sqrt y)^2)))) := by
      rw [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]
    _ = _ := by field_simp

/-- In the cycle application a is length, H is of order m and L is of
order 1/n. The factor a k times the mean of count k is comparable to
q raised to that length. Only the square of one weighted sum remains. -/
theorem tv_sqrt_bound (G : Patterns n r ι) (ν : Set (Counts ι) → ℝ)
    (H L : ℝ) (a : ι → ℝ) (hm : ∀ i, 0 < means G i)
    (hsol : Solutions G ν (fun i k => H / (Real.sqrt (means G i) * Real.sqrt (means G k))))
    (hd : Discrepancies G (fun i k => L * (a i * (a k * means G k)))) :
    tv (countLaw G) ν ≤ H * L * (∑ i, a i * Real.sqrt (means G i))^2 := by
  refine tv_weighted G ν _ _ hsol hd (H * L) (fun i => a i * Real.sqrt (means G i)) ?_
  intro i k
  exact (sqrt_product _ _ (a i) (a k) H L (hm i) (hm k)).le

omit [DecidableEq ι] in
private theorem geom_bound (q : ℝ) (hq : 1 < q) (h : ℕ) (d : ι → ℕ)
    (hinj : Function.Injective d) (hd : ∀ i, d i ≤ h) :
    (∑ i, q ^ d i) ≤ q ^ (h+1) / (q-1) := by
  have hq' : 0 ≤ q := zero_le_one.trans hq.le
  have he (j : ℕ) : (∑ k ∈ range j, q^k) * (q-1) = q^j - 1 := by
    induction j with
    | zero => simp
    | succ j ih => rw [sum_range_succ, add_mul, ih, pow_succ]; ring
  have hsub : univ.image d ⊆ range (h+1) := by
    intro k hk
    obtain ⟨i, _, rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le (hd i))
  calc
    _ = ∑ k ∈ univ.image d, q^k := by rw [sum_image hinj.injOn]
    _ ≤ ∑ k ∈ range (h+1), q^k :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hq' _)
    _ ≤ _ := by
      rw [le_div_iff₀ (sub_pos.mpr hq), he]
      exact sub_le_self _ zero_le_one

private theorem weight_bound (x a M C z : ℝ)
    (hx : 0 < x) (ha : 0 ≤ a ∧ a ≤ M) (hM : 0 ≤ M)
    (hC : 0 ≤ C) (hz : 0 ≤ z) (he : a * x ≤ C * z^2) :
    a * Real.sqrt x ≤ Real.sqrt (M*C) * z := by
  have h : (a * Real.sqrt x)^2 ≤ (Real.sqrt (M*C) * z)^2 := by
    rw [mul_pow, Real.sq_sqrt hx.le, mul_pow, Real.sq_sqrt (mul_nonneg hM hC)]
    calc
      _ = a * (a * x) := by ring
      _ ≤ M * (C * z^2) := mul_le_mul ha.2 he (mul_nonneg ha.1 hx.le) hM
      _ = _ := by ring
  have h' := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (mul_nonneg ha.1 (Real.sqrt_nonneg _)),
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hz)] at h'
  exact h'

/-- Take d to be the half-length, a the full length and M the largest
allowed full length 2h. This gives the finite M² q^(2h) / n rate for
the exact means, conditional on the stated analytic and count estimates. -/
theorem tv_geometric_bound (G : Patterns n r ι) (ν : Set (Counts ι) → ℝ)
    (q H L C M : ℝ) (h : ℕ) (d : ι → ℕ) (a : ι → ℝ)
    (hq : 1 < q) (hH : 0 ≤ H) (hL : 0 ≤ L) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hinj : Function.Injective d) (hd : ∀ i, d i ≤ h)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ M) (hm : ∀ i, 0 < means G i)
    (he : ∀ i, a i * means G i ≤ C * (q ^ d i)^2)
    (hsol : Solutions G ν
      (fun i k => (H*M) / (Real.sqrt (means G i) * Real.sqrt (means G k))))
    (hdis : Discrepancies G
      (fun i k => (L / (n : ℝ)) * (a i * (a k * means G k)))) :
    tv (countLaw G) ν ≤ (H*L*C*(q/(q-1))^2) * (M^2 * q^(2*h) / (n : ℝ)) := by
  have hq' : 0 ≤ q := zero_le_one.trans hq.le
  have hsum : (∑ i, a i * Real.sqrt (means G i)) ≤
      Real.sqrt (M*C) * (q^(h+1) / (q-1)) := by
    calc
      _ ≤ ∑ i, Real.sqrt (M*C) * q ^ d i := sum_le_sum fun i _ =>
        weight_bound _ _ _ _ _ (hm i) (ha i) hM hC (pow_nonneg hq' _) (he i)
      _ = Real.sqrt (M*C) * ∑ i, q ^ d i := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (geom_bound q hq h d hinj hd) (Real.sqrt_nonneg _)
  have hpos : 0 ≤ ∑ i, a i * Real.sqrt (means G i) :=
    sum_nonneg fun i _ => mul_nonneg (ha i).1 (Real.sqrt_nonneg _)
  refine (tv_sqrt_bound G ν (H*M) (L / (n : ℝ)) a hm hsol hdis).trans ?_
  calc
    _ ≤ H*M * (L / (n : ℝ)) * (Real.sqrt (M*C) * (q^(h+1)/(q-1)))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hsum 2) (by positivity)
    _ = _ := by
      rw [mul_pow (Real.sqrt (M*C)), Real.sq_sqrt (mul_nonneg hM hC), pow_succ q h,
        Nat.mul_comm 2 h, pow_mul]
      ring

end Virial.RandomMatching.Stein
