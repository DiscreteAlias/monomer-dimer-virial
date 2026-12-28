import Virial.RandomBound

/-!
Each normalized graph count array determines a unique list of level
amplitudes through n. This removes the existential decomposition from
the moment criterion and gives explicit finite sums for its inputs.
-/

noncomputable section
open Finset Filter Topology

namespace Virial.RandomMatching

theorem level_diag {n q i : ℕ} (hi : i ≤ n) (hq : 2 ≤ q) :
    0 < level n i q i := by
  rw [level_eq_choose hi hi hq, Nat.choose_self, Nat.cast_one]
  have hnq : n ≤ q*n := Nat.le_mul_of_pos_left _ (by omega)
  have he : i ≤ (q+1)*n - i := by rw [Nat.add_mul, one_mul]; omega
  exact div_pos (div_pos zero_lt_one (Nat.cast_pos.mpr (Nat.choose_pos he)))
    (div_pos (Nat.cast_pos.mpr (Nat.choose_pos hi))
      (Nat.cast_pos.mpr (Nat.choose_pos (hi.trans hnq))))

theorem level_zero_of_lt {n i j : ℕ} {q : ℝ} (h : i < j) : level n j q i = 0 := by
  simp [level, B, Nat.choose_eq_zero_of_lt h]

/-- Forward substitution in the lower triangular matrix of level values. -/
def coord (n q : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  (f i - ∑ j ∈ range i, if _h : j < i then coord n q f j * level n j q i else 0) /
    level n i q i
termination_by i
decreasing_by omega

theorem coord_eq (n q : ℕ) (f : ℕ → ℝ) (i : ℕ) :
    coord n q f i = (f i - ∑ j ∈ range i, coord n q f j * level n j q i) / level n i q i := by
  rw [coord]
  have h : (∑ j ∈ range i, if j < i then coord n q f j * level n j q i else 0) =
      ∑ j ∈ range i, coord n q f j * level n j q i :=
    sum_congr rfl fun _ hj => if_pos (mem_range.mp hj)
  simp only [dite_eq_ite, h]

theorem level_expansion {n q i : ℕ} (hi : i ≤ n) (hq : 2 ≤ q) (f : ℕ → ℝ) :
    f i = ∑ j ∈ range (n+1), coord n q f j * level n j q i := by
  calc
    f i = ∑ j ∈ range (i+1), coord n q f j * level n j q i := by
      rw [sum_range_succ, coord_eq n q f i, div_mul_cancel₀ _ (level_diag hi hq).ne']
      ring
    _ = _ := by
      refine sum_subset (range_mono (Nat.succ_le_succ hi)) ?_
      intro j _ hj
      rw [mem_range] at hj
      rw [level_zero_of_lt (by omega : i < j), mul_zero]

theorem coord_unique {n q : ℕ} (hq : 2 ≤ q) (f a : ℕ → ℝ)
    (h : ∀ i, i ≤ n → f i = ∑ j ∈ range (n+1), a j * level n j q i) :
    ∀ i, i ≤ n → coord n q f i = a i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have ht : f i = ∑ j ∈ range (i+1), a j * level n j q i := by
      refine (h i hi).trans (Eq.symm ?_)
      refine sum_subset (range_mono (Nat.succ_le_succ hi)) ?_
      intro j _ hj
      rw [mem_range] at hj
      rw [level_zero_of_lt (by omega : i < j), mul_zero]
    have he : (∑ j ∈ range i, coord n q f j * level n j q i) =
        ∑ j ∈ range i, a j * level n j q i := by
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      rw [ih j hj' (by omega)]
    rw [coord_eq n q f i, he, ht, sum_range_succ, add_sub_cancel_left,
      mul_div_cancel_right₀ _ (level_diag hi hq).ne']

/-- Explicit second moment of each normalized triangular coordinate. -/
def SquareBound (r : ℕ) : Prop :=
  let ρ := 2 * Real.sqrt ((r:ℝ)-1) / (((r:ℝ)-1)+1)
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ j, j ≤ n →
    ∑ A ∈ graphs n r, (coord n (r-1) (normalized r A) j)^2 ≤
      (graphs n r).card * (C * ((j:ℝ)+1) * ρ^j)^2

theorem levelMoments_iff {r : ℕ} (hr : 3 ≤ r) : LevelMoments r ↔ SquareBound r := by
  have hq : 2 ≤ r-1 := by omega
  have heq : (r:ℝ) - 1 = ((r-1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [h] with n hn
    obtain ⟨x,hx,hs⟩ := hn
    intro j hj
    refine le_trans (le_of_eq ?_) (hs j hj)
    refine sum_congr rfl fun A hA => ?_
    have hf := hx A (mem_graphs.mp hA)
    rw [heq] at hf
    rw [coord_unique hq (normalized r A) (x A) hf j hj]
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [h] with n hn
    refine ⟨fun A => coord n (r-1) (normalized r A), ?_, hn⟩
    intro A _ i hi
    rw [heq]
    exact level_expansion hi hq _

/-- Two explicit estimates on sums of matching statistics suffice. The sample
space and all statistics in both hypotheses are defined from adjacency rows. -/
theorem federbush_of_estimates {r : ℕ} (hr : 3 ≤ r)
    (hs : SquareBound r) (hl : LogMoments r (51/50)) :
    Tendsto (fun n => fraction n r (fun A => BothPositive n r (matchingCount A)))
      atTop (𝓝 1) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n => fraction n r (fun A => BothClose n r ε (matchingCount A))) atTop (𝓝 1) :=
  ⟨simultaneous_of_moments hr ((levelMoments_iff hr).2 hs) hl,
    fun _ he => relative_of_moments hr ((levelMoments_iff hr).2 hs) hl he⟩

end Virial.RandomMatching
