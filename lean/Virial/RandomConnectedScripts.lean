import Virial.RandomConnectedCircuitWalk
import Virial.RandomConnectedRouteCover

/-!
# A physical traversal cover from the frozen left slots
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

open Search
variable {n k t : ℕ} {p : Pairing n 3} {a : Prescription n 3} {A : ℝ}
variable {P : Law (Pairing n 3)} {j d : ℕ}
  {R : Finset (Port n × List Bool)} {S : Pairing n 3 → Finset (EdgeSet n 3)}

def tested (U : EdgeSet n 3) (j : ℕ) : Finset (Port n × List Bool) :=
  (U ×ˢ bits j).image fun i => ((false,i.1),i.2)

theorem tested_len (U : EdgeSet n 3) (j : ℕ) :
    ∀ i ∈ tested U j, i.2.length = j := by
  intro i h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact mem_bits.mp (mem_product.mp hx).2

theorem plans_any (X : Type) [Fintype X] (j : ℕ) :
    (plans X j).card ≤ (Fintype.card X * 2)^j := by
  induction j with
  | zero => simp [plans]
  | succ j ih =>
    rw [plans]
    refine card_image_le.trans ?_
    rw [card_product,card_univ,pow_succ',Fintype.card_prod,Fintype.card_bool]
    exact Nat.mul_le_mul_left _ ih

theorem plans_le (j : ℕ) : (plans Unit j).card ≤ 2^j := by
  simpa using plans_any Unit j

theorem tested_card (U : EdgeSet n 3) (j : ℕ) : (tested U j).card ≤ U.card*2^j := by
  refine card_image_le.trans ?_
  rw [card_product]
  exact Nat.mul_le_mul_left _ (card_image_le.trans (plans_le j))

def meets (U : EdgeSet n 3) (j : ℕ) (p : Pairing n 3) :=
  (circuits p j).filter fun s => ¬ Disjoint U s

def unfrozen (U : EdgeSet n 3) (j : ℕ) (p : Pairing n 3) :=
  (meets U j p).filter fun s => ¬ s ⊆ U

theorem all_read {U : EdgeSet n 3} {s : EdgeSet n 3} (h : s ∈ meets U j p) :
    ∃ i ∈ tested U j, trail p i.1 i.2 = s := by
  obtain ⟨h,hx⟩ := mem_filter.mp h
  obtain ⟨hj,hs⟩ := mem_circuits.mp h
  obtain ⟨x,hx,hxs⟩ := not_disjoint_iff.mp hx
  obtain ⟨l,hl,he⟩ := circuit_walk hs hxs
  exact ⟨((false,x),l),mem_image.mpr ⟨(x,l),mem_product.mpr ⟨hx,mem_bits.mpr
    (hl.trans hj)⟩,rfl⟩,he⟩

theorem unfrozen_read (ha : Fits a p) (j : ℕ) :
    displays (tested (known false a) j) p a 1 (unfrozen (known false a) j p) := by
  intro s hs
  obtain ⟨hs,hf⟩ := mem_filter.mp hs
  obtain ⟨i,hi,he⟩ := all_read hs
  refine ⟨i,hi,he,Nat.one_le_iff_ne_zero.mpr fun h => hf ?_⟩
  apply no_hit ha (mem_circuits.mp (mem_filter.mp hs).1).2.1 _ _ _ h
  rw [trail_sub ha,he]
  exact subset_union_right

end Window
end Virial.RandomMatching.Connected
