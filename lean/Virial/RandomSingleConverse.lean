import Virial.RandomSingleExperiment

/-! Sufficiency and impossibility for arbitrary tests of the exact count.
A graph comparison law need only control events of the short cycles. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse
open Estimation

variable {n r k m : ℕ} {p t : Pairing n r}

theorem agree_circuits (hp : SimplePair p) (ht : SimplePair t)
    (he : inventory p m = inventory t m) (hk : k / 2 ≤ m) (d : ℕ) (hd : d ≤ k) :
    circuitCount p d = circuitCount t d := by
  unfold circuitCount
  rw [← Inventory.graphCycles_card hp, ← Inventory.graphCycles_card ht]
  by_cases h : 4 ≤ d ∧ Even d
  · obtain ⟨_,j,hj⟩ := h
    let i : Fin m := ⟨j-1, by omega⟩
    have ha := congrFun he i
    unfold inventory at ha
    rw [show 2*(i.val+1) = d by unfold i; dsimp; omega] at ha
    rw [ha]
  · let i : Fin (k+1) := ⟨d,by omega⟩
    have h₁ := Inventory.graphObserved_zero (pairGraph p) i h
    have h₂ := Inventory.graphObserved_zero (pairGraph t) i h
    exact congrArg Nat.cast (h₁.trans h₂.symm)

theorem agree_loop (hp : Clean p k) (ht : Clean t k)
    (he : ∀ d, d ≤ k → circuitCount p d = circuitCount t d)
    (j : ℕ) (hj : j ≤ k) : loopCoeff p j = loopCoeff t j := by
  have heq (i : ℕ) (hi : i ≤ k) :
      logAt (PowerSeries.mk (loopCoeff p)) i = logAt (PowerSeries.mk (loopCoeff t)) i := by
    have h₁ : Clean p i := fun d h => hp d (h.trans hi)
    have h₂ : Clean t i := fun d h => ht d (h.trans hi)
    rw [h₁.logAt_loop, h₂.logAt_loop, cycleLog, cycleLog, he i hi]
    congr 1
    exact sum_congr rfl fun d hd => by
      have h := mem_range.mp hd
      rw [he d (by omega)]
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hz : j = 0
    · simp [hz]
    apply mul_left_cancel₀ (show (j:ℝ) ≠ 0 by exact_mod_cast hz)
    rw [logAt_pointed (loopCoeff_zero p), logAt_pointed (loopCoeff_zero t)]
    refine sum_congr rfl fun i hi => ?_
    have hu := mem_range.mp hi
    rw [heq (i+1) (by omega), ih (j-(i+1)) (by omega) (by omega)]

theorem same_count (hr : 3 ≤ r) (hk : k ≤ n) (hm : k/2 ≤ m)
    (hp : SimplePair p ∧ Clean p k) (ht : SimplePair t ∧ Clean t k)
    (he : inventory p m = inventory t m) :
    observation p k = observation t k := by
  unfold observation
  rw [← stubCount_nat_of_simple hp.1, ← stubCount_nat_of_simple ht.1,
    extract_count hr hk, extract_count hr hk]
  exact sum_congr rfl fun i hi => by
    rw [agree_loop hp.2 ht.2 (agree_circuits hp.1 ht.1 he hm) i (mem_range_succ_iff.mp hi)]

def fromCycles (n r k m : ℕ) (v : Fin m → ℕ) : ℝ :=
  if h : ∃ p : Pairing n r, (SimplePair p ∧ Clean p k) ∧ inventory p m = v then
    observation h.choose k else 0

theorem fromCycles_correct (hr : 3 ≤ r) (hk : k ≤ n) (hm : k/2 ≤ m)
    (hp : SimplePair p ∧ Clean p k) :
    fromCycles n r k m (inventory p m) = observation p k := by
  have h : ∃ t : Pairing n r, (SimplePair t ∧ Clean t k) ∧ inventory t m = inventory p m :=
    ⟨p,hp,rfl⟩
  rw [fromCycles, dif_pos h]
  exact same_count hr hk hm h.choose_spec.1 hp h.choose_spec.2


def failClean (P : Law (Pairing n r)) (k : ℕ) :=
  eventMass P {p | ¬ (SimplePair p ∧ Clean p k)}

theorem exact_test_bound {μ : Means} {δ : ℝ}
    (hr : 3 ≤ r) (hk : k ≤ n) (hm : k/2 ≤ m)
    (P : Law (Pairing n r)) (A : Set ℝ)
    (ha : NearLaw P (fun p => inventory p m) (productLaw μ m) δ) :
    eventMass (productLaw μ m) (fromCycles n r k m ⁻¹' A) ≤
    eventMass P {p | observation p k ∈ A} + failClean P k + δ := by
  let E := fromCycles n r k m ⁻¹' A
  have hu : eventMass (productLaw μ m) E ≤
      eventMass P ((fun p => inventory p m) ⁻¹' E) + δ := by
    linarith [(abs_le.mp (ha E)).1]
  refine hu.trans (add_le_add (error_union P ?_) le_rfl)
  intro p hp
  by_cases ho : SimplePair p ∧ Clean p k
  · left
    change fromCycles n r k m (inventory p m) ∈ A at hp
    rw [fromCycles_correct hr hk hm ho] at hp
    exact hp
  · exact Or.inr ho

/-- Every decision region in the real observation space pays a uniform
cost, less the finite model approximation and non-clean probabilities. -/
theorem matching_obstruction (μ ν : Means) (hs : Summable (energy μ ν)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {n r k m : ℕ} {δ η : ℝ} (P Q : Law (Pairing n r)),
    3 ≤ r → k ≤ n → k/2 ≤ m →
    NearLaw P (fun p => inventory p m) (productLaw μ m) δ →
    NearLaw Q (fun p => inventory p m) (productLaw ν m) η →
    ∀ A : Set ℝ,
      ε ≤ eventMass P {p | observation p k ∉ A} + eventMass Q {p | observation p k ∈ A}
        + (failClean P k + failClean Q k + δ + η) := by
  obtain ⟨ε,he,h⟩ := subcritical_test_bound μ ν hs
  refine ⟨ε,he,?_⟩
  intro n r k m δ η P Q hr hk hm hp hq A
  have H := (h m (fromCycles n r k m ⁻¹' A)).trans
    (add_le_add (exact_test_bound hr hk hm P Aᶜ hp) (exact_test_bound hr hk hm Q A hq))
  refine H.trans_eq ?_
  change eventMass P {p | observation p k ∉ A} + _ + _ + _ = _
  ring

end Virial.RandomMatching.Inverse
