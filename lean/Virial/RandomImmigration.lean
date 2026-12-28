import Virial.RandomSteinSmooth

/-!
# A single thinned count with Poisson immigration

The kernel starts at a point mass and ends at the target Poisson law.
Differentiation of the finite survival recurrence gives the scalar flow
identity, including when the initial count is zero. Finite absolute sums
have bounds uniform in the initial state.
-/

noncomputable section
open Finset Filter Topology

namespace Virial.RandomMatching.Stein.Flow
open Smoothing

def D (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  (if y = 0 then 0 else f (y-1)) - f y

def K (a u : ℝ) : ℕ → ℕ → ℝ
  | 0 => mass (u*a)
  | n+1 => fun y => K a u n y + (1-u) * D (K a u n) y

theorem D_at_zero (f : ℕ → ℝ) : D f 0 = -f 0 := by simp [D]

theorem D_at_succ (f : ℕ → ℝ) (y : ℕ) : D f (y+1) = f y - f (y+1) := by simp [D]

theorem K_succ (a u : ℝ) (n y : ℕ) :
    K a u (n+1) y = K a u n y + (1-u) * D (K a u n) y := by rw [K]

private theorem commute {f g : ℕ → ℝ} {u : ℝ}
    (h : ∀ y, g y = f y + (1-u) * D f y) (y : ℕ) :
    D g y = D f y + (1-u) * D (D f) y := by
  cases y with
  | zero => simp only [D_at_zero,h]; ring
  | succ y => simp only [D_at_succ,h]; ring

theorem D_succ (a u : ℝ) (n y : ℕ) :
    D (K a u (n+1)) y = D (K a u n) y + (1-u) * D (D (K a u n)) y :=
  commute (K_succ a u n) y

theorem DD_succ (a u : ℝ) (n y : ℕ) :
    D (D (K a u (n+1))) y = D (D (K a u n)) y + (1-u) * D (D (D (K a u n))) y :=
  commute (D_succ a u n) y

theorem K_zero (a : ℝ) (n y : ℕ) : K a 0 n y = if y = n then 1 else 0 := by
  induction n generalizing y with
  | zero =>
    by_cases h : y = 0
    · simp [K,mass,h]
    · simp [K,mass,h,zero_pow h]
  | succ n ih =>
    cases y with
    | zero => simp [K_succ,D_at_zero]
    | succ y =>
      simp only [K_succ,D_at_succ,Nat.succ.injEq]
      rw [← ih y]
      ring

theorem K_one (a : ℝ) (n y : ℕ) : K a 1 n y = mass a y := by
  induction n with
  | zero => simp [K]
  | succ n ih => simp [K_succ,ih]

private theorem D_mass (a : ℝ) : D (mass a) = shift a := by
  funext y
  cases y with
  | zero => exact D_at_zero _
  | succ y => exact D_at_succ _ _

private theorem D_mass_mul (a : ℝ) (y : ℕ) :
    a * D (mass a) y = ((y : ℝ) - a) * mass a y := by
  rw [D_mass,shift_identity]

private theorem mass_deriv (a : ℝ) (y : ℕ) :
    HasDerivAt (fun t => mass t y) (D (mass a) y) a := by
  induction y with
  | zero =>
    rw [D_at_zero]
    simpa [mass] using (hasDerivAt_id' a).neg.exp
  | succ y ih =>
    have hp : (y : ℝ)+1 ≠ 0 := by positivity
    have h (t : ℝ) : t * mass t y / ((y : ℝ)+1) = mass t (y+1) := by
      rw [← mass_step t y, mul_div_cancel_left₀ _ hp]
    have he : (1 * mass a y + a * D (mass a) y) / ((y : ℝ)+1) = D (mass a) (y+1) := by
      rw [D_at_succ,div_eq_iff hp,D_mass_mul]
      linear_combination mass_step a y
    have hd := ((hasDerivAt_id' a).mul ih).div_const ((y : ℝ)+1)
    simpa only [Pi.mul_apply,h,he] using hd

private def velocity (a u : ℝ) (n y : ℕ) :=
  a * D (K a u n) y - (n : ℝ) * D (K a u (n-1)) y

private theorem D_velocity (a u : ℝ) (n y : ℕ) :
    D (velocity a u n) y =
      a * D (D (K a u n)) y - (n : ℝ) * D (D (K a u (n-1))) y := by
  cases y with
  | zero => simp only [D_at_zero,velocity]; ring
  | succ y => simp only [D_at_succ,velocity]; ring

private theorem velocity_step (a u : ℝ) (n y : ℕ) :
    velocity a u (n+1) y = velocity a u n y +
      ((0-1) * D (K a u n) y + (1-u) * D (velocity a u n) y) := by
  have he : (n : ℝ) * D (K a u n) y =
      (n : ℝ) * (D (K a u (n-1)) y + (1-u) * D (D (K a u (n-1))) y) := by
    cases n with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel, D_succ]
  rw [D_velocity,velocity,velocity,Nat.cast_succ,Nat.add_sub_cancel,D_succ]
  linear_combination -he

private theorem deriv_D {v : ℝ → ℕ → ℝ} {w : ℕ → ℝ} {u : ℝ}
    (h : ∀ y, HasDerivAt (fun t => v t y) (w y) u) (y : ℕ) :
    HasDerivAt (fun t => D (v t) y) (D w y) u := by
  cases y with
  | zero => simp_rw [D_at_zero]; exact (h 0).neg
  | succ y => simp_rw [D_at_succ]; exact (h y).sub (h (y+1))

private theorem kernel_deriv (a u : ℝ) (n y : ℕ) :
    HasDerivAt (fun t => K a t n y) (velocity a u n y) u := by
  induction n generalizing y with
  | zero =>
    have h := (mass_deriv (u*a) y).comp u ((hasDerivAt_id' u).mul_const a)
    simpa only [velocity,K,Nat.cast_zero,zero_mul,sub_zero,Function.comp_def,
      one_mul,mul_comm a] using h
  | succ n ih =>
    have hd := deriv_D (v := fun t => K a t n) (w := velocity a u n) ih y
    have ht := (ih y).add (((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id' u)).mul hd)
    rw [velocity_step]
    simp_rw [K_succ]
    exact ht

theorem K_deriv (a u : ℝ) (n y : ℕ) :
    HasDerivAt (fun t => K a t n y)
      (a * D (K a u n) y - (n : ℝ) * D (K a u (n-1)) y) u :=
  kernel_deriv a u n y

theorem K_continuous (a : ℝ) (n y : ℕ) : Continuous (fun t => K a t n y) :=
  continuous_iff_continuousAt.mpr fun u => (K_deriv a u n y).continuousAt

theorem D_continuous (a : ℝ) (n y : ℕ) : Continuous (fun t => D (K a t n) y) := by
  cases y with
  | zero => simp_rw [D_at_zero]; exact (K_continuous a n 0).neg
  | succ y => simp_rw [D_at_succ]; exact (K_continuous a n y).sub (K_continuous a n (y+1))

private def prev (f : ℕ → ℝ) (y : ℕ) : ℝ := if y = 0 then 0 else f (y-1)

private theorem prev_sum (f : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ range m, |prev f j|) ≤ ∑ j ∈ range m, |f j| := by
  cases m with
  | zero => simp
  | succ m =>
    rw [sum_range_succ' (fun j => |prev f j|),sum_range_succ (fun j => |f j|)]
    have h : (∑ j ∈ range m, |f j|) ≤ (∑ j ∈ range m, |f j|) + |f m| :=
      le_add_of_nonneg_right (abs_nonneg _)
    simpa [prev] using h

private theorem diff_sum (f : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ range m, |D f j|) ≤ 2 * ∑ j ∈ range m, |f j| := by
  calc
    _ ≤ ∑ j ∈ range m, (|prev f j| + |f j|) := sum_le_sum fun j _ => abs_sub _ _
    _ ≤ _ := by
      rw [sum_add_distrib,two_mul]
      exact add_le_add (prev_sum f m) le_rfl

private theorem iterate_sum {u b : ℝ} {v : ℕ → ℕ → ℝ} (hu : 0 ≤ u) (hv : u ≤ 1)
    (step : ∀ n y, v (n+1) y = v n y + (1-u) * D (v n) y)
    (hb : ∀ m, (∑ j ∈ range m, |v 0 j|) ≤ b) (n m : ℕ) :
    (∑ j ∈ range m, |v n j|) ≤ b := by
  induction n with
  | zero => exact hb m
  | succ n ih =>
    have he (y : ℕ) : v (n+1) y = u * v n y + (1-u) * prev (v n) y := by
      rw [step]
      unfold D prev
      ring
    calc
      _ ≤ ∑ j ∈ range m, (u * |v n j| + (1-u) * |prev (v n) j|) := by
        refine sum_le_sum fun j _ => ?_
        rw [he]
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg (sub_nonneg.mpr hv)]
      _ ≤ u * b + (1-u) * b := by
        rw [sum_add_distrib,← mul_sum,← mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left ih hu)
          (mul_le_mul_of_nonneg_left ((prev_sum (v n) m).trans ih) (sub_nonneg.mpr hv))
      _ = _ := by ring

private theorem finite_sum {b : ℝ} {f : ℕ → ℝ} (s : Finset ℕ)
    (h : ∀ m, (∑ j ∈ range m, |f j|) ≤ b) : (∑ j ∈ s, |f j|) ≤ b := by
  have ht : s ⊆ range (s.sup id + 1) := fun _ hj =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hj))
  exact (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => abs_nonneg _)).trans (h _)

private theorem mass_prefix {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    (∑ j ∈ range m, mass a j) ≤ 1 := by
  rw [← (mass_total a).tsum_eq]
  exact (mass_total a).summable.sum_le_tsum _ fun j _ => mass_nonneg ha j

private theorem K_prefix {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : u ≤ 1) (n m : ℕ) :
    (∑ j ∈ range m, |K a u n j|) ≤ 1 := by
  refine iterate_sum hu hv (K_succ a u) ?_ n m
  intro l
  have hp := mul_nonneg hu ha
  simp only [K, abs_of_nonneg (mass_nonneg hp _)]
  exact mass_prefix hp l

theorem K_sum {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : u ≤ 1) (n : ℕ) (s : Finset ℕ) :
    (∑ y ∈ s, |K a u n y|) ≤ 1 :=
  finite_sum s (K_prefix ha hu hv n)

theorem D_sum {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : u ≤ 1) (n : ℕ) (s : Finset ℕ) :
    (∑ y ∈ s, |D (K a u n) y|) ≤ 2 := by
  refine finite_sum s fun m => (diff_sum _ _).trans ?_
  linarith only [K_prefix ha hu hv n m]

theorem DD_sum {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : u ≤ 1) (n : ℕ) (s : Finset ℕ) :
    (∑ y ∈ s, |D (D (K a u n)) y|) ≤ 4 := by
  refine finite_sum s fun m => (diff_sum _ _).trans ?_
  linarith only [D_sum ha hu hv n (range m)]

theorem D_smooth {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (hv : u ≤ 1) (n : ℕ) (s : Finset ℕ) :
    (∑ y ∈ s, |D (K a u n) y|) ≤ 1 / Real.sqrt (u*a) := by
  refine finite_sum s fun m =>
    iterate_sum (v := fun k => D (K a u k)) hu.le hv (D_succ a u) ?_ n m
  intro l
  rw [K,D_mass]
  exact shift_prefix (mul_pos hu ha) l

theorem DD_mass_mul (a : ℝ) (y : ℕ) :
    a^2 * D (D (mass a)) y = (((y : ℝ)-a)^2 - y) * mass a y := by
  cases y with
  | zero => simp only [Nat.cast_zero,D_at_zero]; ring
  | succ y =>
    rw [D_at_succ (D (mass a)),Nat.cast_succ]
    calc
      _ = a * (a * D (mass a) y - a * D (mass a) (y+1)) := by ring
      _ = (((y:ℝ)-a) * (a * mass a y) - a * ((y:ℝ)+1-a) * mass a (y+1)) := by
        rw [D_mass_mul,D_mass_mul,Nat.cast_succ]
        ring
      _ = _ := by rw [← mass_step a y]; ring

private theorem poisson_first {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    (∑ j ∈ range m, (j:ℝ) * mass a j) ≤ a := by
  cases m with
  | zero => simpa using ha
  | succ m =>
    rw [sum_range_succ']
    simp only [Nat.cast_succ,Nat.cast_zero,zero_mul,add_zero,mass_step,← mul_sum]
    exact mul_le_of_le_one_right ha (mass_prefix ha m)

private theorem DD_prefix {a : ℝ} (ha : 0 < a) (m : ℕ) :
    (∑ j ∈ range m, |D (D (mass a)) j|) ≤ 2 / a := by
  apply le_of_mul_le_mul_left _ (pow_pos ha 2)
  calc
    _ ≤ ∑ j ∈ range m, (mass a j * ((j:ℝ)-a)^2 + (j:ℝ) * mass a j) := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [← abs_of_nonneg (sq_nonneg a),← abs_mul,DD_mass_mul,abs_mul,
        abs_of_nonneg (mass_nonneg ha.le j)]
      have ht := abs_sub (((j:ℝ)-a)^2) (j:ℝ)
      rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)] at ht
      exact (mul_le_mul_of_nonneg_right ht (mass_nonneg ha.le _)).trans_eq (by ring)
    _ ≤ a + a := by
      rw [sum_add_distrib]
      exact add_le_add (variance_le ha.le m) (poisson_first ha.le m)
    _ = _ := by field_simp; ring

theorem DD_smooth {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (hv : u ≤ 1) (n : ℕ) (s : Finset ℕ) :
    (∑ y ∈ s, |D (D (K a u n)) y|) ≤ 2 / (u*a) := by
  refine finite_sum s fun m =>
    iterate_sum (v := fun k => D (D (K a u k))) hu.le hv (DD_succ a u) ?_ n m
  intro l
  rw [K]
  exact DD_prefix (mul_pos hu ha) l

end Virial.RandomMatching.Stein.Flow
