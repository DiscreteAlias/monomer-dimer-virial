import Virial.TurnWeights
import Virial.ReturnPorts

/-!
# The first-hit recursion on actual centers

The complex component is evaluated with the full first-hit restrictions.
The scalar majorants below can drop those restrictions after grouping.
-/
noncomputable section
namespace Virial.FirstReturn
open Crystal

variable {X : Type*} [DecidableEq X] {n : ℕ}

def gather (t : Disk × Disk) (i : Color n) (d : Color n → Disk) :=
  ∑ j ∈ Finset.univ.erase i, turn t i j * d j

theorem gather_eq (t : Disk × Disk) (i : Color n) (d : Color n → Disk) :
    gather t i d = collect t (half n (!i.1)) ((half n i.1).erase i) d := by
  have he : Finset.univ.erase i = half n (!i.1) ∪ (half n i.1).erase i := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, mem_half]
    by_cases h : j = i
    · simp [h]
    · cases hi : i.1 <;> cases hj : j.1 <;> simp [h]
  have hd : Disjoint (half n (!i.1)) ((half n i.1).erase i) := by
    rw [Finset.disjoint_left]
    intro j ha hb
    have hh := mem_half.mp (Finset.mem_erase.mp hb).2
    simp [hh] at ha
  rw [gather, he, Finset.sum_union hd, collect, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j hj => by simp [turn, mem_half.mp hj]
  · exact Finset.sum_congr rfl fun j hj => by
      simp [turn, mem_half.mp (Finset.mem_erase.mp hj).2]

theorem gather_scale (t : Disk × Disk) (i : Color n) (d : Color n → Disk) (h : ℂ) :
    gather (scale h t.1, scale h t.2) i d = scale h (gather t i d) := by
  rw [gather_eq, gather_eq]
  simp only [collect, ← gain_scale]
  ring

def hit (w : Wiring X n) (t : Disk × Disk) :
    ℕ → Finset (Center X) → (Port X n → Disk) → Port X n → Disk
  | 0, _, _, _ => 0
  | m+1, S, D, x =>
    let y := w.mate x
    if ctr y ∈ S then D y else
      gather t (label y) (fun j => hit w t m (insert (ctr y) S) D (site (ctr y) j))

/-- Every earlier block's payoff is transported linearly and independently. -/
theorem hit_add (w : Wiring X n) (t : Disk × Disk) (m : ℕ) (S : Finset (Center X))
    (D E : Port X n → Disk) (x : Port X n) :
    hit w t m S (D+E) x = hit w t m S D x + hit w t m S E x := by
  induction m generalizing S x with
  | zero => simp [hit]
  | succ m ih =>
    simp only [hit, Pi.add_apply]
    split
    · rfl
    · simp only [gather, ih, mul_add, Finset.sum_add_distrib]

def onlyAt (c : Center X) (D : Port X n → Disk) (y : Port X n) : Disk :=
  if ctr y = c then D y else 0

/-- Nonbacktracking words with a specified initial departure. Each
successor contributes exactly one turn. The final seam costs nothing. -/
def words (w : Wiring X n) (t : Disk × Disk) (a : Disk → ℝ) (start : Port X n) :
    ℕ → Port X n → ℝ
  | 0, _ => 0
  | m+1, x =>
    let y := w.mate x
    (if ctr y = ctr start ∧ y ≠ start then 1 else 0) +
      ∑ j ∈ Finset.univ.erase (label y),
        a (turn t (label y) j) * words w t a start m (site (ctr y) j)

def Nonneg (t : Disk × Disk) := 0 ≤ t.1.2 ∧ 0 ≤ t.2.2

theorem weight_nonneg (n : ℕ) (h : ℂ) (v : ℕ → ℂ) : Nonneg (weights n h v) := by
  obtain ⟨ha,hb⟩ := turns_nonneg v (2*n-1) 0 n (n-1)
  exact ⟨mul_nonneg (sq_nonneg _) ha, mul_nonneg (sq_nonneg _) hb⟩

theorem Nonneg.turn_nonneg {t : Disk × Disk} (ht : Nonneg t) (i j : Color n) :
    0 ≤ (turn t i j).2 := by unfold turn; split; exact ht.2; exact ht.1

end Virial.FirstReturn
