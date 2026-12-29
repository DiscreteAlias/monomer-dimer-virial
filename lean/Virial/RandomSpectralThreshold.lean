import Mathlib

/-!
A harmonic square-summability criterion for finite sums of complex phases.
Taking a shifted difference removes one phase at a time. This avoids any
equidistribution hypothesis on the arguments of the phases.
-/

noncomputable section
open Filter
open scoped BigOperators

namespace Virial.RandomMatching.Inverse.Spectrum

/-- Harmonic square summability, with index starting at zero. -/
def FiniteEnergy (f : ℕ → ℂ) : Prop :=
  Summable (fun n : ℕ => ‖f n‖ ^ 2 / ((n : ℝ) + 1))

theorem FiniteEnergy.shift {f : ℕ → ℂ} (hf : FiniteEnergy f) :
    FiniteEnergy (fun n => f (n+1)) := by
  unfold FiniteEnergy at *
  have h := (summable_nat_add_iff
    (f := fun n : ℕ => ‖f n‖ ^ 2 / ((n : ℝ) + 1)) 1).mpr hf
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (h.mul_left 2)
  intro n
  simp only [Nat.cast_add, Nat.cast_one, ← mul_div_assoc]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg ‖f (n+1)‖) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem FiniteEnergy.constMul {f : ℕ → ℂ} (hf : FiniteEnergy f) (z : ℂ) :
    FiniteEnergy (fun n => z * f n) := by
  unfold FiniteEnergy at *
  refine (hf.mul_left (‖z‖ ^ 2)).congr ?_
  intro n
  rw [norm_mul, mul_pow, mul_div_assoc]

theorem FiniteEnergy.sub {f g : ℕ → ℂ} (hf : FiniteEnergy f) (hg : FiniteEnergy g) :
    FiniteEnergy (fun n => f n - g n) := by
  unfold FiniteEnergy at *
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ ((hf.add hg).mul_left 2)
  intro n
  rw [← add_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h : ‖f n - g n‖ ^ 2 ≤ (‖f n‖ + ‖g n‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
  nlinarith [sq_nonneg (‖f n‖ - ‖g n‖)]

/-- A single nonzero unit phase has divergent harmonic energy. -/
theorem unit_phase {z a : ℂ} (hz : ‖z‖ = 1) (ha : a ≠ 0) :
    ¬ FiniteEnergy (fun n => a * z ^ n) := by
  intro h
  unfold FiniteEnergy at h
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  refine (h.mul_left ((‖a‖ ^ 2)⁻¹)).congr ?_
  intro n
  have h0 : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  simp only [norm_mul, norm_pow, hz, one_pow, mul_one, Nat.cast_add, Nat.cast_one,
    ← mul_div_assoc, inv_mul_cancel₀ h0]

/-- Remove the other finitely many phases successively. Their moduli are
unrestricted here, and the surviving phase must occur only once. -/
theorem isolate_phase (s : Finset ℂ) (D : ℂ → ℂ) {z a : ℂ}
    (hz : ‖z‖ = 1) (ha : a ≠ 0) (hs : z ∉ s) :
    ¬ FiniteEnergy (fun n => a * z ^ n + ∑ w ∈ s, D w * w ^ n) := by
  classical
  induction s using Finset.induction_on generalizing a D with
  | empty =>
    simpa only [Finset.sum_empty, add_zero] using unit_phase hz ha
  | @insert b s hb ih =>
    intro h
    have hzb : z ≠ b := by
      intro hEq
      exact hs (Finset.mem_insert.mpr (Or.inl hEq))
    have hzs : z ∉ s := fun h' => hs (Finset.mem_insert_of_mem h')
    have h' := h.shift.sub (h.constMul b)
    apply ih (D := fun w => D w * (w - b)) (a := a * (z - b))
      (mul_ne_zero ha (sub_ne_zero.mpr hzb)) hzs
    have e : (fun n : ℕ => (a * z ^ (n+1) + ∑ w ∈ insert b s, D w * w ^ (n+1)) -
          b * (a * z ^ n + ∑ w ∈ insert b s, D w * w ^ n)) =
        (fun n : ℕ => a * (z - b) * z ^ n + ∑ w ∈ s, D w * (w - b) * w ^ n) := by
      funext n
      have es : ∑ w ∈ s, D w * (w - b) * w ^ n =
          (∑ w ∈ s, D w * w ^ (n+1)) - b * ∑ w ∈ s, D w * w ^ n := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro w _
        rw [pow_succ]
        ring
      rw [es, Finset.sum_insert hb, Finset.sum_insert hb, pow_succ z, pow_succ b]
      ring
    exact (congrArg FiniteEnergy e).mp h'

/-- All multiplicities at an identical phase have already been combined in D. -/
def signal (s : Finset ℂ) (D : ℂ → ℂ) (n : ℕ) : ℂ :=
  ∑ z ∈ s, D z * z ^ (n+1)

theorem signal_infinite {s : Finset ℂ} {D : ℂ → ℂ}
    (h : ∃ z ∈ s, ‖z‖ = 1 ∧ D z ≠ 0) : ¬ FiniteEnergy (signal s D) := by
  classical
  obtain ⟨z, hz, hn, hd⟩ := h
  have h0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have he : signal s D = (fun n : ℕ => D z * z * z ^ n +
      ∑ w ∈ s.erase z, D w * w * w ^ n) := by
    funext n
    unfold signal
    rw [← Finset.add_sum_erase _ _ hz]
    congr 1
    · rw [pow_succ]; ring
    · apply Finset.sum_congr rfl
      intro w _
      rw [pow_succ]
      ring
  rw [he]
  exact isolate_phase (s.erase z) (fun w => D w * w) hn
    (mul_ne_zero hd h0) (Finset.notMem_erase _ _)

theorem signal_bound (s : Finset ℂ) (D : ℂ → ℂ) (hs : ∀ z ∈ s, ‖z‖ ≤ 1) (n : ℕ) :
    ‖signal s D n‖ ≤ ∑ z ∈ s, ‖D z‖ := by
  unfold signal
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro z hz
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hs z hz))

def scaled (ρ : ℝ) (f : ℕ → ℂ) (n : ℕ) : ℝ :=
  ρ ^ (n+1) * ‖f n‖ ^ 2 / ((n : ℝ) + 1)

theorem scaled_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (f : ℕ → ℂ) (n : ℕ) :
    0 ≤ scaled ρ f n := by
  unfold scaled
  positivity

/-- The normalized bases are allowed anywhere in the closed unit disk.
A single surviving phase on the unit circle forces divergence at equality. -/
theorem scaled_criterion {ρ : ℝ} (hρ : 0 ≤ ρ) (s : Finset ℂ) (D : ℂ → ℂ)
    (hs : ∀ z ∈ s, ‖z‖ ≤ 1) (h : ∃ z ∈ s, ‖z‖ = 1 ∧ D z ≠ 0) :
    Summable (scaled ρ (signal s D)) ↔ ρ < 1 := by
  constructor
  · intro hsum
    by_contra! hlarge
    apply signal_infinite h
    refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ hsum
    intro n
    unfold scaled
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hlarge)
  · intro hsmall
    have hg := summable_geometric_of_lt_one hρ hsmall
    refine Summable.of_nonneg_of_le (scaled_nonneg hρ _) ?_
      (hg.mul_right ((∑ z ∈ s, ‖D z‖) ^ 2))
    intro n
    unfold scaled
    refine (div_le_self (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg n))).trans ?_
    apply mul_le_mul _ _ (sq_nonneg _) (pow_nonneg hρ n)
    · rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hρ n) hsmall.le
    · exact pow_le_pow_left₀ (norm_nonneg _) (signal_bound s D hs n) 2

/-- The reference mean at the even length 2(n+1). -/
def baseline (q : ℝ) (n : ℕ) : ℝ := (q^2)^(n+1) / (2 * ((n : ℝ) + 1))

private theorem normalize_diff (q b : ℝ) (hq : 0 < q) (f : ℕ → ℂ) (n : ℕ)
    {μ ν : ℝ} (hd : |μ - ν| = (b^2)^(n+1) * ‖f n‖ / (4 * ((n : ℝ) + 1))) :
    (μ - ν)^2 = baseline q n * scaled ((b^2)^2 / q^2) f n / 8 := by
  have hp : ((b ^ 2) ^ (n + 1)) ^ 2 = ((b ^ 2) ^ 2) ^ (n + 1) := by
    rw [← pow_mul (b ^ 2) (n + 1) 2, ← pow_mul (b ^ 2) 2 (n + 1), Nat.mul_comm (n + 1) 2]
  rw [← sq_abs, hd, div_pow, mul_pow, hp]
  unfold baseline scaled
  rw [div_pow ((b^2)^2) (q^2) (n+1)]
  have hl : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hq' : (0 : ℝ) < (q ^ 2) ^ (n + 1) := by positivity
  field_simp <;> ring

/-- Comparison with the squared difference defining the Poisson affinity.
The estimates only need to hold in the tail. -/
theorem sqrt_comparison {u μ ν y : ℝ} (hu : 0 < u) (hm : 0 ≤ μ) (hn : 0 ≤ ν)
    (hl : u ≤ μ + ν) (hh : μ + ν ≤ 4 * u) (he : (μ - ν)^2 = u * y / 8) :
    y ≤ 64 * (Real.sqrt μ - Real.sqrt ν)^2 ∧
      (Real.sqrt μ - Real.sqrt ν)^2 ≤ y := by
  have h1 := Real.sq_sqrt hm
  have h2 := Real.sq_sqrt hn
  have heq : (μ - ν)^2 =
      (Real.sqrt μ - Real.sqrt ν)^2 * (Real.sqrt μ + Real.sqrt ν)^2 := by
    rw [← mul_pow, mul_comm (Real.sqrt μ - Real.sqrt ν), ← sq_sub_sq, h1, h2]
  have hsmall : u ≤ (Real.sqrt μ + Real.sqrt ν)^2 := by
    nlinarith only [hl, h1, h2, mul_nonneg (Real.sqrt_nonneg μ) (Real.sqrt_nonneg ν)]
  have hbig : (Real.sqrt μ + Real.sqrt ν)^2 ≤ 8 * u := by
    nlinarith only [hh, h1, h2, sq_nonneg (Real.sqrt μ - Real.sqrt ν)]
  have hd := sq_nonneg (Real.sqrt μ - Real.sqrt ν)
  constructor
  · by_contra! h
    nlinarith only [heq, he, mul_le_mul_of_nonneg_left hbig hd, mul_pos hu (sub_pos.mpr h)]
  · by_contra! h
    nlinarith only [heq, he, mul_le_mul_of_nonneg_left hsmall hd,
      mul_nonneg hu.le hd, mul_pos hu (sub_pos.mpr h)]

/-- Let b denote the retention times the largest changed modulus. Phases
are the squared normalized roots, combined before applying the theorem.
The hypothesis on the mean difference includes *all* smaller phases.
No asymptotic expansion or decay hypothesis on remainders is needed. -/
theorem spectral_threshold {q b : ℝ} (hq : 0 < q) (hb : 0 ≤ b)
    (s : Finset ℂ) (D : ℂ → ℂ) (hs : ∀ z ∈ s, ‖z‖ ≤ 1)
    (h : ∃ z ∈ s, ‖z‖ = 1 ∧ D z ≠ 0) (μ ν : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, 0 ≤ μ n ∧ 0 ≤ ν n ∧
      baseline q n ≤ μ n + ν n ∧ μ n + ν n ≤ 4 * baseline q n ∧
      |μ n - ν n| = (b^2)^(n+1) * ‖signal s D n‖ / (4 * ((n : ℝ) + 1))) :
    Summable (fun n : ℕ => (Real.sqrt (μ n) - Real.sqrt (ν n))^2) ↔ b < Real.sqrt q := by
  have hr : (0 : ℝ) ≤ (b^2)^2 / q^2 := by positivity
  have ht : (b^2)^2 / q^2 < 1 ↔ b < Real.sqrt q := by
    rw [div_lt_iff₀ (by positivity : 0 < q ^ 2), one_mul, sq_lt_sq₀ (sq_nonneg b) hq.le,
      ← sq_lt_sq₀ hb (Real.sqrt_nonneg q), Real.sq_sqrt hq.le]
  have he : ∀ᶠ n in atTop,
      scaled ((b^2)^2 / q^2) (signal s D) n ≤ 64 * (Real.sqrt (μ n) - Real.sqrt (ν n))^2 ∧
      (Real.sqrt (μ n) - Real.sqrt (ν n))^2 ≤ scaled ((b^2)^2 / q^2) (signal s D) n := by
    filter_upwards [hm] with n hn
    obtain ⟨hμ, hν, hl, hh, hd⟩ := hn
    have hu : 0 < baseline q n := by unfold baseline; positivity
    exact sqrt_comparison hu hμ hν hl hh (normalize_diff q b hq (signal s D) n hd)
  rw [← ht, ← scaled_criterion hr s D hs h]
  constructor
  · intro summ
    refine Summable.of_norm_bounded_eventually_nat (summ.mul_left 64) ?_
    filter_upwards [he] with n hn
    rw [Real.norm_of_nonneg (scaled_nonneg hr _ _)]
    exact hn.1
  · intro summ
    refine Summable.of_norm_bounded_eventually_nat summ ?_
    filter_upwards [he] with n hn
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hn.2

end Virial.RandomMatching.Inverse.Spectrum
