import Virial.RandomCoordinates

/-!
# The exchange operator on an intersection size

The transposition walk on the n-subsets of an N-set acts as a
three-term operator. Its eigenvalues identify the levels.
-/
noncomputable section
open Finset
namespace Virial.RandomMatching

def rate (N i : ℕ) : ℝ := i * ((N : ℝ) - i + 1)

def walk (N n : ℕ) (f : ℕ → ℝ) (t : ℕ) : ℝ :=
  ((n : ℝ) - t)^2 * (f (t+1) - f t) +
    t * ((N : ℝ) - 2*n + t) * (f (t-1) - f t)

def scale (N n i : ℕ) : ℝ := (N.choose i : ℝ) / (n.choose i : ℝ)^2

def kernel (N n t i : ℕ) : ℝ := scale N n i * t.choose i

def zonal (n q j t : ℕ) : ℝ := coord n q (kernel ((q+1)*n) n t) j

theorem choose_step_real (t i : ℕ) :
    ((i:ℝ)+1) * t.choose (i+1) = ((t:ℝ)-i) * t.choose i := by
  by_cases h : i ≤ t
  · have e := Nat.choose_succ_right_eq t i
    have e' := congrArg (fun a : ℕ => (a:ℝ)) e
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h] at e'
    nlinarith
  · simp [Nat.choose_eq_zero_of_lt (show t < i from by omega),
      Nat.choose_eq_zero_of_lt (show t < i+1 from by omega)]

theorem choose_lower_real (t i : ℕ) :
    (t:ℝ) * ((t.choose (i+1):ℝ) - (t-1).choose (i+1)) =
      ((t:ℝ)-i) * t.choose i := by
  rw [← choose_step_real]
  cases t with
  | zero => simp
  | succ t =>
    have e := choose_step_real t i
    simp only [Nat.succ_sub_one, Nat.choose_succ_succ, Nat.cast_add, Nat.cast_succ]
    linear_combination -e

theorem scale_step {n N i : ℕ} (hi : i+1 ≤ n) :
    scale N n (i+1) * ((n:ℝ) - i)^2 = rate N (i+1) * scale N n i := by
  have h1 : 0 < (n.choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h2 : 0 < (n.choose (i+1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hi)
  have he : rate N (i+1) = ((i:ℝ)+1) * ((N:ℝ)-i) := by
    rw [rate, Nat.cast_succ]
    ring
  have hn : ((n:ℝ)-i) = ((i:ℝ)+1) * n.choose (i+1) / n.choose i :=
    (eq_div_iff h1.ne').mpr (choose_step_real n i).symm
  rw [he, scale, scale, hn]
  field_simp
  first | exact choose_step_real N i | linear_combination choose_step_real N i

theorem kernel_step {n N i : ℕ} (hi : i+1 ≤ n) (t : ℕ) :
    walk N n (fun u => kernel N n u (i+1)) t =
      rate N (i+1) * (kernel N n t i - kernel N n t (i+1)) := by
  have h : walk N n (fun u => (u.choose (i+1) : ℝ)) t =
      ((n:ℝ)-i)^2 * t.choose i - rate N (i+1) * t.choose (i+1) := by
    rw [walk, Nat.choose_succ_succ, Nat.cast_add, rate, Nat.cast_succ]
    linear_combination -(((N:ℝ) - 2*n + t)) * choose_lower_real t i +
      ((N:ℝ) - i) * choose_step_real t i
  have e := scale_step (N := N) hi
  unfold kernel walk
  unfold walk at h
  linear_combination scale N n (i+1) * h + (t.choose i : ℝ) * e

private theorem choose_adjacent (n s : ℕ) :
    ((n:ℝ)+1-s) * (n+1).choose s = ((n:ℝ)+1) * n.choose s := by
  by_cases h : s ≤ n+1
  · have e := congrArg (fun x : ℕ => (x:ℝ)) (Nat.choose_mul_succ_eq n s)
    simp only [Nat.cast_mul, Nat.cast_sub h, Nat.cast_add, Nat.cast_one] at e
    nlinarith
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < s),
      Nat.choose_eq_zero_of_lt (by omega : n+1 < s)]

theorem rate_pos {n q i : ℕ} (hq : 2 ≤ q) (hi : i+1 ≤ n) :
    0 < rate ((q+1)*n) (i+1) := by
  have h : i+1 ≤ (q+1)*n := hi.trans (Nat.le_mul_of_pos_left _ (by omega))
  have h' : ((i+1:ℕ):ℝ) ≤ ((q+1)*n:ℕ) := by exact_mod_cast h
  exact mul_pos (by positivity) (by linarith)

theorem level_step {n q i s : ℕ} (hq : 2 ≤ q) (hi : i+1 ≤ n) (hs : s ≤ n) :
    rate ((q+1)*n) (i+1) * level n s q i =
      (rate ((q+1)*n) (i+1) - rate ((q+1)*n) s) * level n s q (i+1) := by
  rw [level_eq_choose hs (by omega : i ≤ n) hq, level_eq_choose hs hi hq]
  set N := (q+1)*n
  have hN : 2*n ≤ N := Nat.mul_le_mul_right n (by omega)
  have e : ((N - (i+1) : ℕ) : ℝ) + 1 = (N:ℝ) - i := by
    rw [Nat.cast_sub (by omega), Nat.cast_succ]
    ring
  have a := choose_adjacent i s
  have b := choose_adjacent (N-(i+1)) s
  rw [e, show N - (i+1) + 1 = N-i by omega] at b
  have hc : (0:ℝ) < (N-i).choose s := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hd : (0:ℝ) < (N-(i+1)).choose s := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  simp only [← mul_div_assoc]
  apply congrArg (fun z : ℝ => z / ((n.choose s : ℝ) / (q*n).choose s))
  rw [div_eq_div_iff hc.ne' hd.ne', rate, rate, Nat.cast_succ]
  linear_combination -(((N:ℝ) - i) * ((N-(i+1)).choose s : ℝ)) * a -
    (((i:ℝ) + 1 - s) * ((i+1).choose s : ℝ)) * b

theorem kernel_resolve {n q i : ℕ} (hq : 2 ≤ q) (hi : i ≤ n) (t : ℕ) :
    kernel ((q+1)*n) n t i =
      ∑ s ∈ range (n+1), zonal n q s t * level n s q i :=
  level_expansion hi hq _

theorem level_end {n q s : ℕ} (hq : 2 ≤ q) (hs : s ≤ n) : level n s q n = 1 := by
  have hqn : n ≤ q*n := Nat.le_mul_of_pos_left _ (by omega)
  rw [level_eq_choose hs le_rfl hq, Nat.add_mul, one_mul, Nat.add_sub_cancel]
  exact div_self (div_ne_zero (by exact_mod_cast Nat.choose_ne_zero hs)
    (by exact_mod_cast Nat.choose_ne_zero (hs.trans hqn)))

theorem walk_zonal {n q s : ℕ} (hq : 2 ≤ q) (hs : s ≤ n) (t : ℕ) :
    walk ((q+1)*n) n (zonal n q s) t =
      -rate ((q+1)*n) s * zonal n q s t := by
  let N := (q+1)*n
  let F (i : ℕ) := walk N n (fun u => kernel N n u i) t
  have h₁ : coord n q F s = walk N n (zonal n q s) t := by
    refine coord_unique hq F (fun j => walk N n (zonal n q j) t) ?_ s hs
    intro i hi
    dsimp only [F, walk, N]
    simp_rw [kernel_resolve hq hi]
    rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [← h₁]
  refine coord_unique hq F (fun j => -rate N j * zonal n q j t) ?_ s hs
  intro i hi
  cases i with
  | zero =>
    have hz : F 0 = 0 := by simp [F, walk, kernel, scale]
    rw [hz]
    refine (sum_eq_zero ?_).symm
    intro b _
    by_cases hb : b = 0
    · simp [hb, rate]
    · rw [level_zero_of_lt (show 0 < b by omega), mul_zero]
  | succ i =>
    change walk ((q+1)*n) n (fun u => kernel ((q+1)*n) n u (i+1)) t = _
    rw [kernel_step hi, kernel_resolve hq (by omega : i ≤ n), kernel_resolve hq hi,
      ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun b hb => ?_
    unfold N
    linear_combination zonal n q b t * level_step hq hi (mem_range_succ_iff.mp hb)

end Virial.RandomMatching
