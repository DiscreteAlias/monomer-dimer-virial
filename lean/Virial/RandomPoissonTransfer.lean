import Virial.RandomInventoryCoupling
import Virial.RandomPoissonInventory
import Virial.RandomVirialWeights

/-!
# Reduction of the growing-order Poisson coupling to count probabilities

The hypothesis is a bound on events in the count space. The conclusion gives
one sequence of joint tables, with both full marginals and a mass estimate on
the event of simultaneous prefix agreement and logarithmic approximation.
-/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inventory

variable {n r m : ℕ} {c : ℝ}

def simpleMass (p : Pairing n r) : ℝ :=
  if SimplePair p then 1 / ((eventSet univ (@SimplePair n r)).card : ℝ) else 0

theorem simpleMass_nonneg (p : Pairing n r) : 0 ≤ simpleMass p := by
  unfold simpleMass
  split <;> positivity

theorem simpleMass_event (P : Pairing n r → Prop) :
    (∑ p, if P p then simpleMass p else 0) = simpleProb n r P := by
  have h (p : Pairing n r) : (if P p then simpleMass p else 0) =
      if SimplePair p ∧ P p then 1 / ((eventSet univ (@SimplePair n r)).card : ℝ) else 0 := by
    by_cases hs : SimplePair p <;> by_cases hp : P p <;> simp [simpleMass,hs,hp]
  have hc : (Fintype.card (Pairing n r) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩) :
      (0:ℝ) < Fintype.card (Pairing n r)).ne'
  simp only [h]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one_div]
  unfold simpleProb pairingFraction eventSet
  rw [div_div_eq_mul_div,div_mul_cancel₀ _ hc]

theorem simpleMass_total (hrn : r ≤ n) :
    ∑ p : Pairing n r, simpleMass p = 1 := by
  have h := simpleMass_event (n := n) (r := r) (fun _ => True)
  simpa only [if_true,simpleProb,and_true,div_self (simplicity_pos hrn).ne'] using h

abbrev Table (n r m : ℕ) := Pairing n r → Vector m → ℝ

structure Marginals (J : Table n r m) : Prop where
  nonneg : ∀ p v, 0 ≤ J p v
  rows : ∀ p, HasSum (J p) (simpleMass p)
  cols : ∀ v, ∑ p, J p v = poisson r m v

def CountBound (n r m : ℕ) (ε : ℝ) : Prop :=
  ∀ S : Finset (Vector m), S ⊆ univ.image (@observed n r m) →
    simpleProb n r (fun p => observed m p ∈ S) - ∑ v ∈ S, poisson r m v ≤ ε

def agreement (J : Table n r m) : ℝ :=
  ∑ p, J p (observed m p)

/-- A coupling with the independent Poisson law, given the event bound. -/
theorem poisson_of_countBound (hr : 3 ≤ r) (hrn : r ≤ n) {ε : ℝ}
    (ht : CountBound n r m ε) :
    ∃ J : Table n r m, Marginals J ∧ 1 - ε ≤ agreement J := by
  obtain ⟨J,h₀,h₁,h₂,h₃⟩ := couple (@observed n r m) simpleMass (poisson r m)
    simpleMass_nonneg (simpleMass_total hrn) (poisson_nonneg hr) (poisson_total hr m)
    (fun S hs => by rw [simpleMass_event]; exact ht S hs)
  exact ⟨J,⟨h₀,h₁,h₂⟩,h₃⟩

def onMatch (J : Table n r m) (P : Pairing n r → Vector m → Prop) : ℝ :=
  ∑ p, if P p (observed m p) then J p (observed m p) else 0

theorem onMatch_lower (hrn : r ≤ n) {J : Table n r m} (hJ : Marginals J)
    (P : Pairing n r → Prop) (Q : Pairing n r → Vector m → Prop)
    (h : ∀ p, Q p (observed m p) ↔ P p) :
    simpleProb n r P + agreement J ≤ 1 + onMatch J Q := by
  rw [← simpleMass_event, ← simpleMass_total hrn]
  unfold agreement onMatch
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  by_cases hp : P p
  · rw [if_pos hp, if_pos ((h p).mpr hp)]
  · rw [if_neg hp, if_neg (mt (h p).mp hp), zero_add, add_zero]
    exact le_hasSum (hJ.rows p) _ (fun v _ => hJ.nonneg p v)

/-- Joint mass where the two inventories match and the logarithmic
prefix is close to its centered expansion at the matched vector. -/
def goodMass (J : Table n r m) (b : ℝ) : ℝ :=
  onMatch J (fun p v => prefixDistance m p (extend v) ≤ b)

theorem goodMass_lower (hrn : r ≤ n) {J : Table n r m} (hJ : Marginals J) (b : ℝ) :
    simpleProb n r (fun p => inventoryDistance m p ≤ b) + agreement J ≤
      1 + goodMass J b := by
  apply onMatch_lower hrn hJ
  intro p
  rw [prefixDistance_congr (extend_observed p)]

/-- All randomness of the growing-prefix coupling is reduced to the concrete
finite-event comparison CountBound. J is chosen before the error tolerance. -/
theorem logarithmic_poisson_of_counts (hr : 3 ≤ r) (hc : 0 < c)
    (hu : c < 1 / Real.log ((r:ℝ)-1)) {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (ht : ∀ᶠ n in atTop, CountBound n r (logCut c n) (ε n)) :
    ∃ J : ∀ n, Table n r (logCut c n),
      (∀ᶠ n in atTop, Marginals (J n) ∧ 1 - ε n ≤ agreement (J n)) ∧
      ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
        1 - δ < goodMass (J n) (K * prefixRate n (logCut c n)) := by
  have hex (n : ℕ) : ∃ J : Table n r (logCut c n),
      r ≤ n → CountBound n r (logCut c n) (ε n) → Marginals J ∧ 1 - ε n ≤ agreement J := by
    by_cases h : r ≤ n ∧ CountBound n r (logCut c n) (ε n)
    · obtain ⟨J,hJ⟩ := poisson_of_countBound hr h.1 h.2
      exact ⟨J,fun _ _ => hJ⟩
    · exact ⟨fun _ _ => 0,fun hn h' => (h ⟨hn,h'⟩).elim⟩
  choose J hJ using hex
  have hj : ∀ᶠ n in atTop, Marginals (J n) ∧ 1 - ε n ≤ agreement (J n) := by
    filter_upwards [eventually_ge_atTop r,ht] with n hn h
    exact hJ n hn h
  refine ⟨J,hj,fun δ hd => ?_⟩
  obtain ⟨K,hK,hg⟩ := logarithmic_inventory hr hc hu (by positivity : 0 < δ/2)
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop r,hj,hg,he.eventually (gt_mem_nhds
    (by positivity : 0 < δ/2))] with n hn h₁ h₂ h₃
  have h₄ := goodMass_lower hn h₁.1 (K * prefixRate n (logCut c n))
  linarith only [h₁.2,h₂,h₃,h₄]

theorem virialPrefix_extend (p : Pairing n r) (m : ℕ) :
    virialPrefix r m (extend (observed m p)) = virialPrefix r m (circuitCount p) := by
  unfold virialPrefix orderMax
  apply congrArg sSup
  ext x
  simp only [Set.mem_setOf_eq]
  refine exists_congr fun i => and_congr_right fun _ => and_congr_right fun hi => ?_
  rw [cycleTarget_congr (c := extend (observed m p)) (d := circuitCount p)
    (j := i) r (fun j hj => extend_observed p j (hj.trans hi))]

/-- The same coupling works for the full virial maximum, with the limiting
denominator already in place. -/
theorem virial_poisson_transfer (hr : 3 ≤ r) (hc : 0 < c)
    (hu : c < 1 / Real.log ((r:ℝ)-1)) {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (J : ∀ n, Table n r (logCut c n))
    (hj : ∀ᶠ n in atTop, Marginals (J n) ∧ 1 - ε n ≤ agreement (J n))
    {δ a : ℝ} (hd : 0 < δ) (ha : 0 < a) :
    ∀ᶠ n in atTop, 1 - δ < onMatch (J n) (fun p v =>
      |fullVirial p - virialPrefix r (logCut c n) (extend v)| < a) := by
  have hg := virial_prefix_approximation hr hc hu ha (by positivity : 0 < δ/2)
  filter_upwards [eventually_ge_atTop r,hj,hg,he.eventually (gt_mem_nhds
    (by positivity : 0 < δ/2))] with n hn h₁ h₂ h₃
  have h₄ := onMatch_lower hn h₁.1
    (fun p => |fullVirial p - virialPrefix r (logCut c n) (circuitCount p)| < a)
    (fun p v => |fullVirial p - virialPrefix r (logCut c n) (extend v)| < a)
    (fun p => by rw [virialPrefix_extend])
  linarith only [h₁.2,h₂,h₃,h₄]

end Virial.RandomMatching.Inventory
