import Virial.MatchingCounts

/-! Vertex deletion interlaces consecutive coefficient ratios.
Cross-products keep the inequalities valid at the edge of the support. -/
noncomputable section
namespace Virial.Dimer
open Finset

def ConcaveCounts (a : ℕ → ℕ) : Prop :=
  ∀ i j : ℕ, j ≤ i → a (i+1) * a j ≤ a (j+1) * a i

structure Interlaces (a b : ℕ → ℕ) : Prop where
  high : ∀ i j : ℕ, j ≤ i → b i * a j ≤ a i * b j
  low : ∀ i j : ℕ, j ≤ i → a (i+1) * b j ≤ a (j+1) * b i

private theorem build {Y : Type*} (N : Finset Y) (a b : ℕ → ℕ) (c : Y → ℕ → ℕ)
    (hz : a 0 = b 0) (hr : ∀ i, a (i+1) = b (i+1) + ∑ y ∈ N, c y i)
    (hc : ConcaveCounts b) (ih : ∀ y ∈ N, Interlaces b (c y)) :
    Interlaces a b := by
  constructor
  · intro i j h
    cases i with
    | zero =>
      have : j = 0 := by omega
      rw [this,hz]
    | succ i =>
      cases j with
      | zero =>
        rw [hz,hr]
        exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      | succ j =>
        rw [hr j,hr i,mul_add,add_mul,mul_sum,sum_mul]
        apply Nat.add_le_add_left
        apply sum_le_sum
        intro y hy
        rw [mul_comm (c y i)]
        exact (ih y hy).low i j (Nat.le_of_succ_le_succ h)
  · intro i j h
    rw [hr i,hr j,add_mul,add_mul,sum_mul,sum_mul]
    refine Nat.add_le_add (hc i j h) (sum_le_sum fun y hy => ?_)
    rw [mul_comm (c y j)]
    exact (ih y hy).high i j h

private theorem cancel {a b : ℕ → ℕ} (h : Interlaces a b)
    {i j : ℕ} (hj : j ≤ i) (hb : 0 < b j) :
    a (i+1) * a j ≤ a (j+1) * a i := by
  apply (mul_le_mul_iff_left₀ hb).mp
  calc
    _ = a (i+1) * b j * a j := by ring
    _ ≤ a (j+1) * b i * a j := Nat.mul_le_mul_right _ (h.low i j hj)
    _ = a (j+1) * (b i * a j) := by ring
    _ ≤ a (j+1) * (a i * b j) := Nat.mul_le_mul_left _ (h.high i j hj)
    _ = _ := by ring

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]

/-- Simultaneous induction on the induced vertex set. For cancellation,
choose a deletion preserving a matching of the smaller size. -/
theorem count_shape (s : Finset V) : ConcaveCounts (count G s) ∧
    ∀ x ∈ s, Interlaces (count G s) (count G (s.erase x)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hd (x : V) (hx : x ∈ s) : Interlaces (count G s) (count G (s.erase x)) := by
      have ht := ih (s.erase x) (erase_ssubset hx)
      refine build ((G.neighborFinset x).filter fun y => y ∈ s) _ _
        (fun y => count G ((s.erase x).erase y)) (by rw [count_zero,count_zero])
        (count_rec G s x hx) ht.1 ?_
      intro y hy
      obtain ⟨ha,hs⟩ := mem_filter.mp hy
      exact ht.2 y (mem_erase.mpr ⟨((G.mem_neighborFinset x y).mp ha).ne.symm,hs⟩)
    refine ⟨?_,hd⟩
    intro i j hj
    by_cases ha : 0 < count G s (i+1)
    · obtain ⟨x,hx,hb⟩ := spare G ha hj
      exact cancel (hd x hx) hj hb
    · rw [Nat.eq_zero_of_not_pos ha,zero_mul]
      exact Nat.zero_le _

end Virial.Dimer
