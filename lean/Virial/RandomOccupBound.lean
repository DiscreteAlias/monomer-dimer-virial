import Virial.RandomOccupRows

/-!
# Fewer occupied rows give a lower power of the number of rows
-/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching

variable {n r e a : ℕ}

namespace Occupancy

private theorem fiber_bound (F : Finset (Finset (Fin n × Fin r))) (t : Finset (Fin n)) :
    (F.filter (fun s => occupiedRows s = t)).card ≤ 2^(t.card*r) := by
  have h : F.filter (fun s => occupiedRows s = t) ⊆
      (t ×ˢ (univ : Finset (Fin r))).powerset := by
    intro s hs
    apply mem_powerset.mpr
    intro x hx
    refine mem_product.mpr ⟨?_,mem_univ _⟩
    rw [← (mem_filter.mp hs).2]
    exact mem_image.mpr ⟨x,hx,rfl⟩
  refine (card_le_card h).trans_eq ?_
  rw [card_powerset, card_product, card_univ, Fintype.card_fin]

private theorem layer_bound (F : Finset (Finset (Fin n × Fin r))) (k : ℕ) :
    (F.filter (fun s => (occupiedRows s).card = k)).card ≤ n.choose k * 2^(k*r) := by
  let T := (univ : Finset (Fin n)).powersetCard k
  have he : F.filter (fun s => (occupiedRows s).card = k) =
      F.filter (fun s => occupiedRows s ∈ T) := by
    ext s
    simp [T]
  rw [he, ← sum_card_fiberwise_eq_card_filter]
  calc
    _ ≤ ∑ _t ∈ T, 2^(k*r) := by
      refine sum_le_sum fun t ht => ?_
      have ht' : t.card = k := (mem_powersetCard.mp ht).2
      exact (fiber_bound F t).trans_eq (by rw [ht'])
    _ = _ := by simp [T,card_powersetCard]

theorem support_bound (F : Finset (Finset (Fin n × Fin r))) (hn : 0 < n)
    (hF : ∀ s ∈ F, (occupiedRows s).card ≤ a) :
    F.card ≤ ((a+1)*2^(a*r))*n^a := by
  have he : F.filter (fun s => (occupiedRows s).card ∈ range (a+1)) = F := by
    exact filter_eq_self.mpr fun s hs => mem_range_succ_iff.mpr (hF s hs)
  calc
    _ = (F.filter (fun s => (occupiedRows s).card ∈ range (a+1))).card :=
      congrArg Finset.card he.symm
    _ = ∑ k ∈ range (a+1), (F.filter (fun s => (occupiedRows s).card = k)).card := by
      rw [← sum_card_fiberwise_eq_card_filter]
    _ ≤ ∑ _k ∈ range (a+1), n^a * 2^(a*r) := by
      refine sum_le_sum fun k hk => ?_
      have hka := mem_range_succ_iff.mp hk
      have hkn : n.choose k ≤ n^k := by
        refine le_trans ?_ (Nat.descFactorial_le_pow n k)
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      exact (layer_bound F k).trans (Nat.mul_le_mul
        (hkn.trans (pow_le_pow_right₀ hn hka))
        (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right r hka)))
    _ = _ := by simp [mul_assoc,mul_left_comm,mul_comm]

theorem excess_bound (hn : 0 < n) (r : ℕ) (ha : e ≤ 2*a+2) :
    (eligibleSets n r e).card ≤ (doubleSets n r e).card + ((a+1)*2^(a*r))*n^a := by
  have h : (eligibleSets n r e \ doubleSets n r e).card ≤ ((a+1)*2^(a*r))*n^a := by
    refine support_bound _ hn ?_
    intro s hs
    obtain ⟨hs,hd⟩ := mem_sdiff.mp hs
    obtain ⟨hc,hg⟩ := mem_eligibleSets.mp hs
    have ht := hg.card_lt (fun h => hd (mem_doubleSets.mpr ⟨hc,h⟩))
    omega
  rw [card_sdiff_of_subset (doubleSets_subset n r e)] at h
  omega

theorem zero_eq (n r : ℕ) : eligibleSets n r 0 = doubleSets n r 0 := by
  refine Subset.antisymm ?_ (doubleSets_subset n r 0)
  intro s hs
  obtain ⟨hc,hg⟩ := mem_eligibleSets.mp hs
  refine mem_doubleSets.mpr ⟨hc,?_⟩
  by_contra hd
  have := hg.card_lt hd
  omega

end Occupancy
end Virial.RandomMatching
