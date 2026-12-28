import Virial.RandomStein

/-!
# Poisson smoothing of second differences

A finite summation by parts and a finite variance identity bound the cost
of moving a difference onto a Poisson probability mass. Two independent
immigration halves let us do this twice, including in the same coordinate.
The final comparison takes the representation after thinning as input.
-/

noncomputable section
open Finset Filter Topology

namespace Virial.RandomMatching.Stein.Smoothing

/-- Poisson probability at a nonnegative integer. -/
def mass (a : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-a) * (a^k / (k.factorial : ℝ))

theorem mass_total (a : ℝ) : HasSum (mass a) 1 := by
  have h : HasSum (fun k : ℕ => a^k / (k.factorial : ℝ)) (Real.exp a) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp a
  have hm := h.mul_left (Real.exp (-a))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
  exact hm

theorem mass_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : 0 ≤ mass a k := by
  unfold mass
  positivity

theorem mass_step (a : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * mass a (k+1) = a * mass a k := by
  unfold mass
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  have hk : (k.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
  have hp : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp <;> ring

private theorem mass_prefix {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    (∑ k ∈ range m, mass a k) ≤ 1 := by
  rw [← (mass_total a).tsum_eq]
  exact (mass_total a).summable.sum_le_tsum _ (fun k _ => mass_nonneg ha k)

/-- The boundary correction has a useful sign once the cutoff exceeds a. -/
theorem variance_prefix (a : ℝ) (m : ℕ) :
    (∑ k ∈ range m, mass a k * ((k : ℝ) - a)^2) =
      a * (∑ k ∈ range m, mass a k) + (m : ℝ) * (a - m) * mass a m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : ((m : ℝ) + 1) * (a - ((m : ℝ) + 1)) * mass a (m+1) =
        (a - ((m : ℝ) + 1)) * (a * mass a m) := by
      rw [← mass_step a m]
      ring
    rw [sum_range_succ, sum_range_succ, ih, Nat.cast_succ, h]
    ring

theorem variance_le {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    (∑ k ∈ range m, mass a k * ((k : ℝ) - a)^2) ≤ a := by
  obtain ⟨N,hN⟩ := exists_nat_gt a
  let j := max m N
  have hm : m ≤ j := le_max_left _ _
  have hj : a ≤ (j : ℝ) := hN.le.trans (Nat.cast_le.mpr (le_max_right _ _))
  have ht : (j : ℝ) * (a-j) * mass a j ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hj)) (mass_nonneg ha j)
  calc
    _ ≤ ∑ k ∈ range j, mass a k * ((k : ℝ) - a)^2 :=
      sum_le_sum_of_subset_of_nonneg
        (fun k hk => mem_range.mpr ((mem_range.mp hk).trans_le hm))
        (fun k _ _ => mul_nonneg (mass_nonneg ha k) (sq_nonneg _))
    _ ≤ _ := by
      rw [variance_prefix]
      exact (add_le_of_nonpos_right ht).trans (mul_le_of_le_one_right ha (mass_prefix ha j))

/-- Unit translate of the mass minus the original mass, with zero extension. -/
def shift (a : ℝ) : ℕ → ℝ
  | 0 => -mass a 0
  | k+1 => mass a k - mass a (k+1)

theorem shift_identity (a : ℝ) (k : ℕ) :
    a * shift a k = ((k : ℝ) - a) * mass a k := by
  cases k with
  | zero => simp [shift]
  | succ k => rw [shift, Nat.cast_succ, mul_sub, sub_mul, mass_step]

/-- The absolute sum of shifted mass differences is at most a^(-1/2). -/
theorem shift_prefix {a : ℝ} (ha : 0 < a) (m : ℕ) :
    (∑ k ∈ range m, |shift a k|) ≤ 1 / Real.sqrt a := by
  have hpoint (k : ℕ) :
      2 * Real.sqrt a * a * |shift a k| ≤ mass a k * ((k : ℝ)-a)^2 + a * mass a k := by
    have h := congrArg (fun x : ℝ => |x|) (shift_identity a k)
    simp only [abs_mul, abs_of_pos ha, abs_of_nonneg (mass_nonneg ha.le k)] at h
    have hs := sq_nonneg (|(k : ℝ)-a| - Real.sqrt a)
    rw [sub_sq, sq_abs, Real.sq_sqrt ha.le] at hs
    rw [mul_assoc (2 * Real.sqrt a) a, h]
    linarith only [mul_nonneg hs (mass_nonneg ha.le k)]
  have hsum : 2 * Real.sqrt a * a * (∑ k ∈ range m, |shift a k|) ≤ 2*a := by
    rw [mul_sum]
    calc
      _ ≤ ∑ k ∈ range m, (mass a k * ((k : ℝ)-a)^2 + a * mass a k) :=
        sum_le_sum fun k _ => hpoint k
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, two_mul a]
        exact add_le_add (variance_le ha.le m) (mul_le_of_le_one_right ha.le (mass_prefix ha.le m))
  rw [le_div_iff₀ (Real.sqrt_pos.mpr ha)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*a by positivity)
  linarith only [hsum]

/-- Absolute summability and the bound for the whole translated difference. -/
theorem shift_l1 {a : ℝ} (ha : 0 < a) :
    Summable (fun k => |shift a k|) ∧ (∑' k, |shift a k|) ≤ 1 / Real.sqrt a := by
  have ht : Summable (fun k => mass a (k+1)) :=
    (summable_nat_add_iff 1).mpr (mass_total a).summable
  have h : Summable (fun k => |shift a (k+1)|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_
      ((mass_total a).summable.add ht)
    intro k
    change |mass a k - mass a (k+1)| ≤ mass a k + mass a (k+1)
    simpa only [abs_of_nonneg (mass_nonneg ha.le k),
      abs_of_nonneg (mass_nonneg ha.le (k+1))] using abs_sub (mass a k) (mass a (k+1))
  have hs : Summable (fun k => |shift a k|) := (summable_nat_add_iff 1).mp h
  exact ⟨hs, le_of_tendsto_of_tendsto' hs.hasSum.tendsto_sum_nat
    tendsto_const_nhds (fun m => shift_prefix ha m)⟩

/-- Expectation against a mass on the nonnegative integers. -/
def avg (p f : ℕ → ℝ) : ℝ := ∑' k, p k * f k

private theorem avg_summable {p f : ℕ → ℝ} {M : ℝ}
    (hp : ∀ k, 0 ≤ p k) (ht : HasSum p 1) (hf : ∀ k, |f k| ≤ M) :
    Summable (fun k => p k * f k) := by
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) ?_ (ht.summable.mul_right M)
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp k)]
  exact mul_le_mul_of_nonneg_left (hf k) (hp k)

theorem avg_bound {p f : ℕ → ℝ} {M : ℝ}
    (hp : ∀ k, 0 ≤ p k) (ht : HasSum p 1) (hf : ∀ k, |f k| ≤ M) :
    |avg p f| ≤ M := by
  have h := avg_summable hp ht hf
  have hM := ht.mul_right M
  rw [one_mul] at hM
  unfold avg
  refine le_of_tendsto_of_tendsto' h.hasSum.tendsto_sum_nat.abs hM.tendsto_sum_nat ?_
  intro m
  change |∑ k ∈ range m, p k * f k| ≤ ∑ k ∈ range m, p k * M
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun k _ => ?_
  rw [abs_mul, abs_of_nonneg (hp k)]
  exact mul_le_mul_of_nonneg_left (hf k) (hp k)

private theorem avg_sub {p f g : ℕ → ℝ} {M : ℝ}
    (hp : ∀ k, 0 ≤ p k) (ht : HasSum p 1)
    (hf : ∀ k, |f k| ≤ M) (hg : ∀ k, |g k| ≤ M) :
    avg p (fun k => f k - g k) = avg p f - avg p g := by
  have h := (avg_summable hp ht hf).hasSum.sub (avg_summable hp ht hg).hasSum
  simpa only [avg, mul_sub] using h.tsum_eq

/-- Finite summation by parts retains the last boundary term. -/
theorem shift_sum (a : ℝ) (f : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ range m, mass a k * (f (k+1) - f k)) =
      (∑ k ∈ range (m+1), shift a k * f k) + mass a m * f m := by
  induction m with
  | zero => simp [shift]
  | succ m ih =>
    rw [sum_range_succ (fun k => mass a k * (f (k+1) - f k)) m, ih,
      sum_range_succ (fun k => shift a k * f k) (m+1),
      show shift a (m+1) = mass a m - mass a (m+1) from rfl]
    ring

private theorem diff_abs {f : ℕ → ℝ} {M : ℝ} (hf : ∀ k, |f k| ≤ M) (k : ℕ) :
    |f (k+1) - f k| ≤ 2*M := by
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (hf _) (hf _))

/-- Move one difference onto a Poisson mass, then let the boundary term vanish. -/
theorem diff_bound {a M : ℝ} {f : ℕ → ℝ} (ha : 0 < a) (hf : ∀ k, |f k| ≤ M) :
    |avg (mass a) (fun k => f (k+1) - f k)| ≤ (1 / Real.sqrt a) * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf 0)
  have h := avg_summable (mass_nonneg ha.le) (mass_total a) (diff_abs hf)
  have hz := (mass_total a).summable.tendsto_atTop_zero
  have hb := ((tendsto_const_nhds (x := 1 / Real.sqrt a)).add hz).mul_const M
  rw [add_zero] at hb
  unfold avg
  refine le_of_tendsto_of_tendsto' h.hasSum.tendsto_sum_nat.abs hb ?_
  intro m
  change |∑ k ∈ range m, mass a k * (f (k+1) - f k)| ≤
    (1 / Real.sqrt a + mass a m) * M
  rw [shift_sum, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ k ∈ range (m+1), |shift a k| * M := by
        refine sum_le_sum fun k _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hf k) (abs_nonneg _)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (shift_prefix ha _) hM
  · rw [abs_mul, abs_of_nonneg (mass_nonneg ha.le m)]
    exact mul_le_mul_of_nonneg_left (hf m) (mass_nonneg ha.le m)

def mixed (f : ℕ → ℕ → ℝ) (u v : ℕ) : ℝ :=
  (f (u+1) (v+1) - f (u+1) v) - (f u (v+1) - f u v)

/-- Move one difference onto each of two independent Poisson variables. -/
theorem mixed_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (f : ℕ → ℕ → ℝ) (hf : ∀ u v, |f u v| ≤ 1) :
    |avg (mass a) (fun u => avg (mass b) (mixed f u))| ≤
      min 4 (1 / (Real.sqrt a * Real.sqrt b)) := by
  have hd (u : ℕ) : ∀ v, |f u (v+1) - f u v| ≤ 2*1 := diff_abs (hf u)
  refine le_min ?_ ?_
  · refine avg_bound (mass_nonneg ha.le) (mass_total a) (fun u => ?_)
    refine avg_bound (mass_nonneg hb.le) (mass_total b) (fun v => ?_)
    unfold mixed
    exact (abs_sub _ _).trans ((add_le_add (hd (u+1) v) (hd u v)).trans_eq (by norm_num))
  · let g := fun u => avg (mass b) (fun v => f u (v+1) - f u v)
    have hg (u : ℕ) : |g u| ≤ 1 / Real.sqrt b := by
      simpa only [g, mul_one] using diff_bound hb (hf u)
    have he (u : ℕ) : avg (mass b) (mixed f u) = g (u+1) - g u :=
      avg_sub (f := fun v => f (u+1) (v+1) - f (u+1) v)
        (g := fun v => f u (v+1) - f u v) (mass_nonneg hb.le) (mass_total b) (hd (u+1)) (hd u)
    simp_rw [he]
    simpa only [div_mul_div_comm, one_mul] using diff_bound ha hg

variable {ι : Type*} [DecidableEq ι]

/-- Conditional expectation over the survival of a single added individual. -/
def survive (z : ℝ) (i : ι) (g : Counts ι → ℝ) (x : Counts ι) : ℝ :=
  (1-z) * g x + z * g (birth x i)

/-- At a fixed background count, contributions with either added individual
absent cancel in the mixed difference. -/
theorem survival_cancel (z : ℝ) (g : Counts ι → ℝ) (x : Counts ι) (i k : ι) :
    (survive z k (survive z i g) x - survive z k g x) - (survive z i g x - g x) =
      z^2 * (grad g i (birth x k) - grad g i x) := by
  unfold survive grad
  ring

/-- Insert two independent groups of immigrants. The coordinates may coincide. -/
def insertTwo (x : Counts ι) (k i : ι) (u v : ℕ) : Counts ι :=
  fun j => x j + (if j = k then u else 0) + (if j = i then v else 0)

private theorem insert_left (x : Counts ι) (k i : ι) (u v : ℕ) :
    insertTwo x k i (u+1) v = birth (insertTwo x k i u v) k := by
  funext j
  by_cases hj : j = k
  · subst j
    simp [insertTwo, birth, putAt] <;> omega
  · simp [insertTwo, birth, putAt, hj]

private theorem insert_right (x : Counts ι) (k i : ι) (u v : ℕ) :
    insertTwo x k i u (v+1) = birth (insertTwo x k i u v) i := by
  funext j
  by_cases hi : j = i
  · subst j
    simp [insertTwo, birth, putAt] <;> omega
  · simp [insertTwo, birth, putAt, hi]

def averagedMixed (a b : ℝ) (g : Counts ι → ℝ) (x : Counts ι) (i k : ι) : ℝ :=
  avg (mass a) fun u => avg (mass b) fun v =>
    grad g i (birth (insertTwo x k i u v) k) - grad g i (insertTwo x k i u v)

/-- Both differences are smoothed even for i = k. -/
theorem averagedMixed_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (g : Counts ι → ℝ) (hg : ∀ y, |g y| ≤ 1) (x : Counts ι) (i k : ι) :
    |averagedMixed a b g x i k| ≤ min 4 (1 / (Real.sqrt a * Real.sqrt b)) := by
  let f := fun u v => g (insertTwo x k i u v)
  have he (u v : ℕ) :
      grad g i (birth (insertTwo x k i u v) k) - grad g i (insertTwo x k i u v) =
        mixed f u v := by
    unfold grad mixed f
    rw [insert_right x k i (u+1) v, insert_right x k i u v, insert_left x k i u v]
  have he' : averagedMixed a b g x i k =
      avg (mass a) (fun u => avg (mass b) (mixed f u)) := by
    unfold averagedMixed
    refine congrArg (avg (mass a)) (funext fun u => ?_)
    exact congrArg (avg (mass b)) (funext (he u))
  rw [he']
  exact mixed_bound ha hb f (fun _ _ => hg _)

/-- Each of the two independent halves receives its own difference. Any
remaining randomness is averaged with the law w. Multiplication by z²
accounts for survival of both added individuals. -/
theorem thinning_bound {u z μ ν : ℝ} (hu : 0 < u) (hm : 0 < μ) (hn : 0 < ν)
    (g : Counts ι → ℝ) (hg : ∀ y, |g y| ≤ 1) (i k : ι)
    (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (ht : HasSum w 1) (x : ℕ → Counts ι) :
    |z^2 * avg w (fun j => averagedMixed (u*μ/2) (u*ν/2) g (x j) i k)| ≤
      z^2 * min 4 (2 / (u * (Real.sqrt μ * Real.sqrt ν))) := by
  have hs : Real.sqrt (u*μ/2) * Real.sqrt (u*ν/2) =
      (u * (Real.sqrt μ * Real.sqrt ν)) / 2 := by
    rw [show u*μ/2 = (u/2)*μ by ring, show u*ν/2 = (u/2)*ν by ring]
    simp only [Real.sqrt_mul (show 0 ≤ u/2 by positivity)]
    calc
      _ = (Real.sqrt (u/2))^2 * (Real.sqrt μ * Real.sqrt ν) := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity : 0 ≤ u/2)]; ring
  have he : 1 / (Real.sqrt (u*μ/2) * Real.sqrt (u*ν/2)) =
      2 / (u * (Real.sqrt μ * Real.sqrt ν)) := by
    rw [hs, div_div_eq_mul_div, one_mul]
  rw [abs_mul, abs_of_nonneg (sq_nonneg z), ← he]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg z)
  refine avg_bound hw ht fun j => ?_
  exact averagedMixed_bound (by positivity) (by positivity) g hg (x j) i k

private theorem avg_mul (p f : ℕ → ℝ) (c : ℝ) :
    avg p (fun j => c * f j) = c * avg p f := by
  unfold avg
  rw [← tsum_mul_left]
  exact tsum_congr fun j => by ring

/-- The pointwise second difference after independent survival and immigration.
The input g may be any event indicator. The coordinates need not be distinct. -/
theorem survival_smoothing {u μ ν : ℝ} (z : ℝ) (hu : 0 < u) (hm : 0 < μ) (hn : 0 < ν)
    (g : Counts ι → ℝ) (hg : ∀ y, |g y| ≤ 1) (i k : ι)
    (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (ht : HasSum w 1) (x : ℕ → Counts ι) :
    |avg w (fun j => avg (mass (u*μ/2)) (fun s => avg (mass (u*ν/2)) (fun t =>
      let y := insertTwo (x j) k i s t
      (survive z k (survive z i g) y - survive z k g y) - (survive z i g y - g y))))| ≤
      z^2 * min 4 (2 / (u * (Real.sqrt μ * Real.sqrt ν))) := by
  simp only [survival_cancel, avg_mul]
  exact thinning_bound (z := z) hu hm hn g hg i k w hw ht x

end Virial.RandomMatching.Stein.Smoothing
