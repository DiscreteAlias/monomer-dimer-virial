import Virial.RandomConnectedDriftBound

/-!
# Planting preserves agreement outside at most two source slots
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

variable {n r m : ℕ} {P : Law (Pairing n r)} {A : ℝ}
  {s t : EdgeSet n r} {x y : Stub n r} {p q : Pairing n r}

def nearbyPair (p q : Pairing n r) :=
  ∃ a b : Stub n r, ∀ z, z ≠ a → z ≠ b → p z = q z

theorem input_swap (p : Pairing n r) (a b : Stub n r) :
    nearbyPair p ((Equiv.swap a b).trans p) := by
  refine ⟨a,b,fun z ha hb => ?_⟩
  rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne ha hb]

theorem step_distance (h : nearbyPair p q) (x y : Stub n r) :
    nearbyPair (Forcing.step p x y) (Forcing.step q x y) := by
  obtain ⟨a,b,he⟩ := h
  have hw (z) (hz : z ≠ x) (ha : z ≠ a) (hb : z ≠ b) (hy : p z ≠ y) :
      Forcing.step p x y z = Forcing.step q x y z := by
    rw [step_keeps _ hz hy,step_keeps _ hz (by rw [← he z ha hb]; exact hy),he z ha hb]
  have hm (z) (hz : z ≠ p.symm y) : p z ≠ y := by
    intro he
    apply hz
    exact p.injective (he.trans (p.apply_symm_apply _).symm)
  by_cases hx : x = a
  · refine ⟨p.symm y,b,fun z hz hb => ?_⟩
    by_cases he : z = x
    · rw [he,step_hits,step_hits]
    exact hw z he (by rwa [← hx]) hb (hm z hz)
  by_cases hy : x = b
  · refine ⟨a,p.symm y,fun z ha hz => ?_⟩
    by_cases he : z = x
    · rw [he,step_hits,step_hits]
    exact hw z he ha (by rwa [← hy]) (hm z hz)
  refine ⟨a,b,fun z ha hb => ?_⟩
  by_cases hz : z = x
  · rw [hz,step_hits,step_hits]
  by_cases hzy : p z = y
  · have hq : q z = y := (he z ha hb).symm.trans hzy
    have h1 : p.symm y = z := by rw [← hzy,p.symm_apply_apply]
    have h2 : q.symm y = z := by rw [← hq,q.symm_apply_apply]
    simp only [Forcing.step,Equiv.trans_apply,h1,h2,Equiv.swap_apply_right,he x hx hy]
  exact hw z hz ha hb hzy

theorem force_distance (h : nearbyPair p q) (a : Prescription n r) :
    nearbyPair (force a p) (force a q) := by
  induction a with
  | nil => exact h
  | cons e a ih => exact step_distance ih _ _

theorem distance_two (h : nearbyPair p q) :
    (univ.filter fun z => p z ≠ q z).card ≤ 2 := by
  obtain ⟨a,b,he⟩ := h
  have hu : (univ.filter fun z => p z ≠ q z) ⊆ ({a,b} : EdgeSet n r) := by
    intro z hz
    simp only [mem_insert,mem_singleton]
    by_contra! hc
    exact (mem_filter.mp hz).2 (he z hc.1 hc.2)
  refine (card_le_card hu).trans ?_
  exact (card_insert_le _ _).trans (by simp)

end Window
end Virial.RandomMatching.Connected
