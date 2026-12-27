import Virial.ReturnComparison

/-! Geometric prefix weights and the finite-depth truncation error. -/
noncomputable section
namespace Virial.FirstReturn
open Crystal Filter
open scoped Topology

def rad (x : ℝ) : Disk := (0,x)

def Model.Z (M : Model) (n : ℕ) : ℝ :=
  n * (block n M.v).1.2 + ((n-1 : ℕ) : ℝ) * (block n M.v).2.2

def Model.ratio (M : Model) (n : ℕ) := ‖M.h‖^2 * M.Z n

def Model.prefactor (M : Model) (n : ℕ) := (1+M.Z n) / (1-M.ratio n)

def Model.trunc (M : Model) : ℝ :=
  ‖(missing M.z M.h).1‖ + |(missing M.z M.h).2| + |(1:ℝ)/M.z.im|

def Model.tail (M : Model) (n : ℕ) (B : ℝ) : ℕ → ℝ
  | 0 => M.trunc
  | k+1 => M.ratio n * (M.tail n B k + B)

variable {M : Model} {n : ℕ} {B : ℝ}

theorem Z_nn (M : Model) (n : ℕ) : 0 ≤ M.Z n := by
  have hh : Nonneg (block n M.v) := turns_nonneg M.v _ _ _ _
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hh.1) (mul_nonneg (Nat.cast_nonneg _) hh.2)

theorem ratio_nn (M : Model) (n : ℕ) : 0 ≤ M.ratio n :=
  mul_nonneg (sq_nonneg _) (Z_nn _ _)

theorem tail_nn (M : Model) (n : ℕ) (hB : 0 ≤ B) (k : ℕ) :
    0 ≤ M.tail n B k := by
  induction k with
  | zero => rw [Model.tail]; unfold Model.trunc; positivity
  | succ k ih => rw [Model.tail]; exact mul_nonneg (ratio_nn _ _) (add_nonneg ih hB)

theorem tail_limit (h : M.ratio n < 1) (B : ℝ) :
    Tendsto (M.tail n B) atTop (𝓝 (M.ratio n * B / (1-M.ratio n))) := by
  let L := M.ratio n * B / (1-M.ratio n)
  have hfix : L = M.ratio n * (L+B) := by
    have hn := (sub_pos.mpr h).ne'
    unfold L
    field_simp
    ring
  have he : M.tail n B = fun k : ℕ => (M.ratio n)^k * (M.trunc - L) + L := by
    funext k
    induction k with
    | zero => simp [Model.tail]
    | succ k ih =>
      rw [Model.tail, ih, pow_succ']
      linear_combination -hfix
  rw [he]
  simpa [L] using (((tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_nn M n) h).mul_const
    (M.trunc-L)).add_const L)

theorem gather_add (t : Disk × Disk) (i : Color n) (d e : Color n → Disk) :
    gather t i (fun j => d j + e j) = gather t i d + gather t i e := by
  simp only [gather, mul_add, Finset.sum_add_distrib]

theorem gather_rad (t : Disk × Disk) (i : Color n) (b : ℝ) :
    gather t i (fun _ => rad b) =
      rad ((n*t.1.2 + ((n-1 : ℕ) : ℝ)*t.2.2)*b) := by
  rw [gather_eq, collect, Finset.sum_const, Finset.sum_const,
    Finset.card_erase_of_mem (mem_half.mpr rfl), card_half, card_half]
  apply Prod.ext
  · change t.1.1 * (n • (0:ℂ)) + t.2.1 * ((n-1) • (0:ℂ)) = 0
    simp
  · change t.1.2 * (n • b) + t.2.2 * ((n-1) • b) = _
    simp only [nsmul_eq_mul, rad]
    ring

theorem gather_ratio (M : Model) (i : Color n) (b : ℝ) :
    gather (M.turns n) i (fun _ => rad b) = rad (M.ratio n * b) := by
  rw [gather_rad]
  simp only [Model.turns, weights, scale, Model.ratio, Model.Z]
  congr 1
  ring

theorem hit_zero {X : Type*} [DecidableEq X] (w : Wiring X n) (t : Disk × Disk)
    (m : ℕ) (S : Finset (Center X)) (x : Port X n) :
    hit w t m S 0 x = 0 := by
  induction m generalizing S x with
  | zero => simp [hit]
  | succ m ih => simp [hit, gather, ih]

end Virial.FirstReturn
