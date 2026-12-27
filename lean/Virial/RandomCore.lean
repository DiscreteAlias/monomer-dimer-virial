import Mathlib

/-!
Finite differences for bipartite matching counts.
The two reference arrays omit affine terms, which vanish at orders at least two.
-/

noncomputable section
open Finset

namespace Virial.RandomMatching

def diff : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, i => f i
  | k + 1, f, i => diff k f (i + 1) - diff k f i

def L (a : ℝ) (i : ℕ) : ℝ :=
  ∑ s ∈ range i, Real.log (a - s)

def dRef (n r i : ℕ) : ℝ :=
  L n i - L ((n : ℝ) - 1/2) i - L ((r : ℝ) * n) i

def uRef (n r i : ℕ) : ℝ :=
  -2 * L n i + L ((r : ℝ) * n) i

def B (n j i : ℕ) : ℝ := (i.choose j : ℝ) / n.choose j

def coeff (n : ℕ) (h : ℕ → ℝ) (j : ℕ) : ℝ :=
  n.choose j * diff j h 0

def wt (n : ℕ) (R : ℝ) (h : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (n+1), R^j * |coeff n h j|

end Virial.RandomMatching

namespace Virial.RandomMatching

theorem diff_add (k : ℕ) (f g : ℕ → ℝ) (i : ℕ) :
    diff k (fun t => f t + g t) i = diff k f i + diff k g i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp only [diff, ih]; ring

theorem diff_sub (k : ℕ) (f g : ℕ → ℝ) (i : ℕ) :
    diff k (fun t => f t - g t) i = diff k f i - diff k g i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp only [diff, ih]; ring

theorem diff_mul (k : ℕ) (a : ℝ) (f : ℕ → ℝ) (i : ℕ) :
    diff k (fun t => a * f t) i = a * diff k f i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp only [diff, ih]; ring

theorem diff_one (f : ℕ → ℝ) (i : ℕ) : diff 1 f i = f (i+1) - f i := by
  rfl

theorem diff_succ_left (k : ℕ) (f : ℕ → ℝ) (i : ℕ) :
    diff (k+1) f i = diff k (diff 1 f) i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [diff, ih, ih]; rfl

theorem diff_congr {k i : ℕ} {f g : ℕ → ℝ}
    (h : ∀ t, i ≤ t → t ≤ i+k → f t = g t) :
    diff k f i = diff k g i := by
  induction k generalizing i with
  | zero => exact h i le_rfl le_rfl
  | succ k ih =>
    rw [diff, diff, ih (i := i+1) (by intro t ht hu; exact h t (by omega) (by omega)),
      ih (i := i) (by intro t ht hu; exact h t ht (by omega))]

theorem diff_affine {k : ℕ} (hk : 2 ≤ k) (a b : ℝ) (i : ℕ) :
    diff k (fun t => a + b * t) i = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction t generalizing i with
  | zero => norm_num [diff]; ring
  | succ t ih => rw [← Nat.add_assoc, diff, ih, ih, sub_self]

theorem wt_nonneg (n : ℕ) {R : ℝ} (hR : 0 ≤ R) (h : ℕ → ℝ) : 0 ≤ wt n R h :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hR _) (abs_nonneg _)

end Virial.RandomMatching
