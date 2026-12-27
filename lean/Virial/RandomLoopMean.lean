import Virial.RandomOccupMean

/-! The unconditional pairing mean counts labelled matchings. -/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching

variable {n r i : ℕ}

theorem stubDistinct_image (p : Pairing n r) (s : Finset (Fin n × Fin r)) :
    StubDistinct (Equiv.refl _) (s.image p) ↔ StubDistinct p s := by
  constructor
  · intro h a ha b hb he
    exact p.injective (h _ (mem_image_of_mem p ha) _ (mem_image_of_mem p hb) he)
  · intro h a ha b hb he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact congrArg p (h _ hx _ hy he)

theorem stubSets_eq_filter (p : Pairing n r) (i : ℕ) :
    stubSets p i = (stubSets (Equiv.refl (Fin n × Fin r)) i).filter
      (fun s => StubDistinct (Equiv.refl _) (s.image p)) := by
  ext s
  rw [mem_filter, mem_stubSets, mem_stubSets, stubDistinct_image]
  simp only [IsStubMatching, and_self, and_assoc]

/-- Uniformity of the image of an i-set gives the exact matching mean. -/
theorem pairAvg_stubCount (hr : 3 ≤ r) (hi : i ≤ n) :
    pairAvg (fun p : Pairing n r => (stubCount p i : ℝ)) = pairingMean n r i := by
  let E : Pairing n r := Equiv.refl _
  have he (s : Finset (Fin n × Fin r)) :
      s ∈ stubSets E i ↔ s.card = i ∧ StubDistinct E s := by
    simp only [mem_stubSets, IsStubMatching, E, and_self]
  calc
    _ = (stubCount E i : ℝ)^2 / ((n*r).choose i : ℝ) := by
      refine Eq.trans ?_ (pairAvg_filter_card (StubDistinct E) (stubSets E i) he)
      refine congrArg pairAvg (funext fun p => ?_)
      rw [stubCount, stubSets_eq_filter]
    _ = _ := by
      have h : i ≤ r*n := hi.trans (Nat.le_mul_of_pos_left _ (by omega))
      have hc : 0 < ((r*n).choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h)
      have hf : 0 < (i.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [show stubCount E i = n.choose i * r^i from stubCount_refl _ _ _,
        Nat.cast_mul, Nat.cast_pow, Nat.mul_comm n r, pairingMean,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, Nat.mul_comm 2 i, pow_mul]
      field_simp <;> ring

end Virial.RandomMatching
