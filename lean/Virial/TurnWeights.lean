import Virial.ReturnDisk
import Virial.Network

/-!
# Summing internal simple paths by their exit

The first component multiplies squares of complex amplitudes. The
second multiplies squared moduli. All sums over a complete block
precede any estimate of the first component by a norm.
-/
noncomputable section
namespace Virial.FirstReturn
open Crystal

def gain (f : ℂ) : Disk := (f^2, ‖f‖^2)

theorem gain_mul (a b : ℂ) : gain (a*b) = gain a * gain b := by
  apply Prod.ext <;> simp [gain, mul_pow]

theorem gain_scale (x : ℂ) (d : Disk) : gain x * d = scale x d := rfl

/-- There are a free ports on the next half and b on the other half.
After taking one step these counts become b and a-1. -/
def turns (v : ℕ → ℂ) : ℕ → ℕ → ℕ → ℕ → Disk × Disk
  | 0, _, _, _ => (0,0)
  | m+1, j, a, b =>
    let t := turns v m (j+1) b (a-1)
    (gain (v (j+1)) * (1 + (a-1) • t.2), gain (v (j+1)) * (a • t.1))

variable {ι : Type*} [DecidableEq ι]

def collect (t : Disk × Disk) (s q : Finset ι) (d : ι → Disk) :=
  t.1 * (∑ x ∈ s, d x) + t.2 * ∑ x ∈ q, d x

private theorem sum_erase (s : Finset ι) (d : ι → Disk) :
    ∑ x ∈ s, (∑ y ∈ s.erase x, d y) = (s.card-1) • ∑ x ∈ s, d x := by
  by_cases h : s = ∅
  · simp [h]
  have ht := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
  suffices (∑ x ∈ s, (∑ y ∈ s.erase x, d y)) + (∑ x ∈ s, d x) =
      (s.card-1) • (∑ x ∈ s, d x) + (∑ x ∈ s, d x) from add_right_cancel this
  rw [← Finset.sum_add_distrib, ← succ_nsmul, Nat.sub_add_cancel ht]
  exact (Finset.sum_congr rfl (fun x hx => Finset.sum_erase_add _ _ hx)).trans
    (Finset.sum_const _)

/-- Erasure forbids a second visit. For a specified endpoint on the
next half, exactly a-1 first steps leave that endpoint available. -/
theorem collect_step (v : ℕ → ℂ) (m j : ℕ) (s q : Finset ι) (d : ι → Disk) :
    collect (turns v (m+1) j s.card q.card) s q d =
      ∑ x ∈ s, scale (v (j+1)) (d x +
        collect (turns v m (j+1) q.card (s.card-1)) q (s.erase x) d) := by
  rw [turns]
  simp only [collect, ← gain_scale]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, ← Finset.mul_sum, sum_erase]
  simp only [nsmul_eq_mul]
  ring

def block (n : ℕ) (v : ℕ → ℂ) := turns v (2*n-1) 0 n (n-1)

def partialPath (v : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | j+1 => partialPath v j * v (j+1)

/-- These coefficients count paths to one fixed exit, with no division
or symmetry assumption on the far end of the bridge. -/
theorem block_three (v : ℕ → ℂ) :
    block 3 v =
      (gain (partialPath v 1) + 4*gain (partialPath v 3) + 4*gain (partialPath v 5),
       3*gain (partialPath v 2) + 6*gain (partialPath v 4)) := by
  change turns v 5 0 3 2 = _
  norm_num [turns, partialPath, gain_mul, nsmul_eq_mul]
  <;> first | (constructor <;> ring) | ring

theorem block_four (v : ℕ → ℂ) :
    block 4 v =
      (gain (partialPath v 1) + 9*gain (partialPath v 3) + 36*gain (partialPath v 5) +
        36*gain (partialPath v 7),
       4*gain (partialPath v 2) + 24*gain (partialPath v 4) + 48*gain (partialPath v 6)) := by
  change turns v 7 0 4 3 = _
  norm_num [turns, partialPath, gain_mul, nsmul_eq_mul]
  <;> first | (constructor <;> ring) | ring

/-- The final bridge is cut. Each intermediate block contributes one
arrival factor and the internal paths to its departure port. -/
def weights (n : ℕ) (h : ℂ) (v : ℕ → ℂ) : Disk × Disk :=
  (scale h (block n v).1, scale h (block n v).2)

def turn {n : ℕ} (t : Disk × Disk) (i j : Color n) :=
  if i.1 = j.1 then t.2 else t.1

theorem turns_nonneg (v : ℕ → ℂ) (m j a b : ℕ) :
    0 ≤ (turns v m j a b).1.2 ∧ 0 ≤ (turns v m j a b).2.2 := by
  induction m generalizing j a b with
  | zero => simp [turns]
  | succ m ih =>
    obtain ⟨ho, hs⟩ := ih (j+1) b (a-1)
    rw [turns]
    change 0 ≤ ‖v (j+1)‖^2 * (1 + (a-1) • (turns v m (j+1) b (a-1)).2.2) ∧
      0 ≤ ‖v (j+1)‖^2 * (a • (turns v m (j+1) b (a-1)).1.2)
    simp only [nsmul_eq_mul]
    constructor <;> positivity

end Virial.FirstReturn
