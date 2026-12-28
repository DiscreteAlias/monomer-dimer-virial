import Virial.RandomFlowComparison
import Virial.RandomUniversalMaxima
import Virial.RandomCubicMaxima

/-!
# Independent Poisson approximation on the full logarithmic range

A finite event comparison suffices, since the random pairing has finite
support. The complement gives the opposite side for every event. The raw
estimate then passes to simple graphs and to a joint law coupling both
full matching maxima to the same Poisson inventory.
-/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inventory
open Stein

variable {r n m : ℕ} {c : ℝ}

theorem raw_total (hr : 3 ≤ r) (m : ℕ) : HasSum (rawPoisson r m) 1 :=
  productMass_total (Flow.rateVector r m) (Flow.rateVector_nonneg hr)

theorem raw_nonneg (hr : 3 ≤ r) (y : Vector m) : 0 ≤ rawPoisson r m y :=
  productMass_nonneg (Flow.rateVector_nonneg hr) y

private def rawEvent (r : ℕ) (P : Vector m → Prop) :=
  ∑' y, if P y then rawPoisson r m y else 0

private theorem raw_summable (hr : 3 ≤ r) (P : Vector m → Prop) :
    Summable (fun y => if P y then rawPoisson r m y else 0) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (raw_total hr m).summable
  · intro y
    split; exacts [raw_nonneg hr y,le_rfl]
  · intro y
    split; exacts [le_rfl,raw_nonneg hr y]

private theorem raw_upper (hr : 3 ≤ r) (n : ℕ) (P : Vector m → Prop) :
    pairingFraction n r (fun p => P (observed m p)) - rawEvent r P ≤ totalRate n r m := by
  let T := eventSet univ (fun p : Pairing n r => P (observed m p))
  let S := T.image (observed m)
  have hs (v : Vector m) (hv : v ∈ S) : P v := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    exact (mem_eventSet.mp hp).2
  have he : (fun p : Pairing n r => P (observed m p)) = (fun p => observed m p ∈ S) := by
    funext p
    exact propext ⟨(fun hp => mem_image_of_mem _ (mem_eventSet.mpr ⟨mem_univ _,hp⟩)),hs _⟩
  have hl : ∑ v ∈ S, rawPoisson r m v ≤ rawEvent r P := by
    refine le_trans ?_ ((raw_summable hr P).sum_le_tsum S ?_)
    · exact le_of_eq (sum_congr rfl fun v hv => (if_pos (hs v hv)).symm)
    · intro v _
      split; exacts [raw_nonneg hr v,le_rfl]
  rw [he]
  exact (sub_le_sub_left hl _).trans (abs_le.mp (Flow.finite_comparison hr n S)).2

theorem full_raw_bound (hr : 3 ≤ r) (n m : ℕ) : RawBound n r m (totalRate n r m) := by
  intro P
  let Q := fun y => ¬ P y
  have he : rawEvent r P + rawEvent r Q = 1 := by
    unfold rawEvent
    rw [← (raw_summable hr P).tsum_add (raw_summable hr Q)]
    refine (tsum_congr ?_).trans (raw_total hr m).tsum_eq
    intro v
    by_cases h : P v <;> simp [Q,h]
  have hp : pairingFraction n r (fun p => P (observed m p)) +
      pairingFraction n r (fun p => Q (observed m p)) = 1 := by
    let F := fun p : Pairing n r => P (observed m p)
    have hx : eventSet univ (fun p => ¬ F p) = univ.filter (fun p => ¬ F p) := by
      ext p
      simp only [mem_eventSet, mem_filter]
    have hc : (eventSet univ F).card + (eventSet univ (fun p => ¬ F p)).card =
        Fintype.card (Pairing n r) := by
      rw [hx]
      unfold eventSet
      exact (card_filter_add_card_filter_not (s := univ) F).trans card_univ
    unfold pairingFraction
    rw [← add_div, ← Nat.cast_add]
    exact (congrArg (fun x : ℕ => (x:ℝ) / Fintype.card (Pairing n r)) hc).trans
      (div_self (pairCard_pos n r).ne')
  change |pairingFraction n r (fun p => P (observed m p)) - rawEvent r P| ≤ _
  rw [abs_le]
  exact ⟨by linarith only [he,hp,raw_upper hr n Q],raw_upper hr n P⟩

/-- Explicit polynomial loss for the pairing model. This bound needs no
upper restriction on the fixed positive slope. It tends to zero below
the reciprocal logarithm of the branching factor. -/
theorem raw_logarithmic_rate (hr : 3 ≤ r) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, RawBound n r (logCut c n)
      (((4+24*Real.log (2*((r:ℝ)-1))) * 16200000 * (r:ℝ)^2) *
        ((logCut c n:ℝ)^9 * ((r:ℝ)-1)^logCut c n / n)) := by
  filter_upwards [force_cutoff_eventually r hc] with n h
  intro P
  exact (full_raw_bound hr n (logCut c n) P).trans
    (totalRate_bound hr h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)

theorem logarithmic_count_bound (hr : 3 ≤ r) (hc : 0 < c)
    (hu : c < 1 / Real.log ((r:ℝ)-1)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, CountBound n r (logCut c n) (ε n) :=
  countBound_of_raw hr hc (totalRate_tendsto hr hc hu)
    (Eventually.of_forall fun n => full_raw_bound hr n _)

/-- The table is fixed before specifying any probability tolerance. -/
theorem logarithmic_poisson (hr : 3 ≤ r) (hc : 0 < c)
    (hu : c < 1 / Real.log ((r:ℝ)-1)) :
    ∃ (ε : ℕ → ℝ) (J : ∀ n, Table n r (logCut c n)), Tendsto ε atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, Marginals (J n) ∧ 1 - ε n ≤ agreement (J n)) ∧
      ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
        1 - δ < goodMass (J n) (K * prefixRate n (logCut c n)) := by
  obtain ⟨ε,he,h⟩ := logarithmic_count_bound hr hc hu
  obtain ⟨J,hj,hg⟩ := logarithmic_poisson_of_counts hr hc hu he h
  exact ⟨ε,J,he,hj,hg⟩

def jointApprox (m : ℕ) (a : ℝ) (p : Pairing n r) (z : ℕ → ℝ) : Prop :=
  |fullGraphError p - graphPrefix n r m z| / graphScale r n < a ∧
  |fullVirial p - virialPrefix r m z| < a

/-- Both full maxima, on their respective scales, use the same Poisson vector.
This comparison does not presume the limiting law of either functional. -/
theorem full_joint_poisson (hr : 3 ≤ r) (hc : 1 < c * Real.log r)
    (hu : c < 1 / Real.log ((r:ℝ)-1)) :
    ∃ (ε : ℕ → ℝ) (J : ∀ n, Table n r (logCut c n)), Tendsto ε atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, Marginals (J n) ∧ 1 - ε n ≤ agreement (J n)) ∧
      (∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
        1 - δ < goodMass (J n) (K * prefixRate n (logCut c n))) ∧
      ∀ δ a : ℝ, 0 < δ → 0 < a → ∀ᶠ n in atTop,
        1-δ < onMatch (J n) (fun p v => jointApprox (logCut c n) a p (extend v)) := by
  have hp : (2:ℝ) < r := by exact_mod_cast (show 2 < r by omega)
  obtain ⟨ε,J,he,hj,hg⟩ := logarithmic_poisson hr (slope_pos_of_center hp hc) hu
  refine ⟨ε,J,he,hj,hg,?_⟩
  intro δ a hd ha
  filter_upwards [eventually_ge_atTop r,hj,full_joint_inventory hr hc hu
    (by positivity : 0 < δ/2) ha,he.eventually (gt_mem_nhds (by positivity : 0 < δ/2))]
    with n hn h₁ h₂ h₃
  let P := fun p : Pairing n r => jointApprox (logCut c n) a p (circuitCount p)
  let Q := fun (p : Pairing n r) (v : Vector (logCut c n)) =>
    jointApprox (logCut c n) a p (extend v)
  have h₄ := onMatch_lower hn h₁.1 P Q (by
    intro p
    simp only [P,Q,jointApprox,graphPrefix_extend,virialPrefix_extend])
  change 1-δ/2 < simpleProb n r P at h₂
  change 1-δ < onMatch (J n) Q
  linarith only [h₁.2,h₂,h₃,h₄]

end Virial.RandomMatching.Inventory
