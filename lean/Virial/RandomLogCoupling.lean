import Virial.RandomReversePrefix
import Virial.RandomCleanLog

/-!
# Logarithmic-order approximation by cycle counts

The actual cycle inventory gives an unconditional approximation in the uniform
simple pairing law. A coupling to another inventory need only agree with it
with probability tending to one. The latter statement does not construct the
Poisson coupling.
-/
noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Classical
namespace Virial.RandomMatching

def simpleProb (n r : ℕ) (P : Pairing n r → Prop) : ℝ :=
  pairingFraction n r (fun p => SimplePair p ∧ P p) / pairingFraction n r SimplePair

def prefixDistance {n r : ℕ} (m : ℕ) (p : Pairing n r) (z : ℕ → ℝ) : ℝ :=
  truncMass m (fun j => coeff n (sampleLog p) j - cycleTarget r z j)

def inventoryDistance {n r : ℕ} (m : ℕ) (p : Pairing n r) : ℝ :=
  prefixDistance m p (circuitCount p)

variable {n r : ℕ} {c : ℝ}

theorem simpleProb_inter_le (hrn : r ≤ n) (P Q T : Pairing n r → Prop)
    (h : ∀ p, SimplePair p → P p → Q p → T p) :
    simpleProb n r P + simpleProb n r Q ≤ simpleProb n r T + 1 := by
  let F := fun R : Pairing n r → Prop => eventSet univ (fun p => SimplePair p ∧ R p)
  have hu : F P ∪ F Q ⊆ eventSet univ SimplePair := by
    intro p hp
    simp only [F,mem_union,mem_eventSet] at hp ⊢
    tauto
  have hi : F P ∩ F Q ⊆ F T := by
    intro p hp
    simp only [F,mem_inter,mem_eventSet] at hp ⊢
    exact ⟨hp.1.1,hp.1.2.1,h p hp.1.2.1 hp.1.2.2 hp.2.2.2⟩
  have hh : (F P).card + (F Q).card ≤ (F T).card + (eventSet univ (@SimplePair n r)).card := by
    rw [← card_union_add_card_inter, Nat.add_comm]
    exact Nat.add_le_add (card_le_card hi) (card_le_card hu)
  have hp := simplicity_pos hrn
  unfold simpleProb
  rw [← add_div, ← div_self hp.ne', ← add_div]
  refine div_le_div_of_nonneg_right ?_ hp.le
  unfold pairingFraction
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (by positivity)

theorem prefixDistance_congr {m : ℕ} {p : Pairing n r} {z : ℕ → ℝ}
    (hz : ∀ k, k ≤ m → z k = circuitCount p k) :
    prefixDistance m p z = inventoryDistance m p := by
  refine truncMass_congr fun j hj => ?_
  apply congrArg (fun x => coeff n (sampleLog p) j - x)
  unfold cycleTarget logPull
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have h := hz (i+1) (by omega)
  rw [cycleLog,cycleLog,h]
  exact congrArg (fun x => _ * (circuitCount p (i+1) - center r (i+1) + x))
    (sum_congr rfl fun d hd => by rw [hz d (by rw [mem_range] at hd; omega)])

/-- The coefficient vector of the actual graph is approximated by the
centered logarithmic cycle expansion, at a rate uniform over a growing prefix. -/
theorem logarithmic_inventory (hr : 3 ≤ r) (hc : 0 < c)
    (hu : c < 1 / Real.log ((r : ℝ)-1)) {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, 1-δ < simpleProb n r
      (fun p => inventoryDistance (logCut c n) p ≤ K * prefixRate n (logCut c n)) := by
  obtain ⟨M,_,ht⟩ := residual_tight hr (by norm_num : (1:ℝ) ≤ 1)
    (by norm_num) (δ/2) (by positivity)
  refine ⟨2 * prefixConstant r M, mul_pos (by norm_num) (prefixConstant_pos _ _), ?_⟩
  have hh := (clean_log_simple hr hc hu).eventually
    (lt_mem_nhds (by linarith : 1-δ/2 < 1))
  filter_upwards [eventually_ge_atTop r, ht, hh, smallCut_eventually r hc,
    prefixConstant_small r M hc] with n hn h₁ h₂ h₃ h₄
  let P := fun A : Adj n => wt n 1 (residual n r (matchingCount A)) ≤ M
  let Q := fun p : Pairing n r => Clean p (logCut c n)
  let T := fun p : Pairing n r => inventoryDistance (logCut c n) p ≤
    2 * prefixConstant r M * prefixRate n (logCut c n)
  have h₅ := simpleProb_inter_le hn (fun p => P (pairGraph p)) Q T (by
    intro p hp hw hq
    have hm := h₃.half
    exact matching_prefix_bound hr h₃ hp hq (fun _ _ => rfl)
      ((truncMass_le_wt (by omega : logCut c n ≤ n) _).trans hw) h₄)
  have ht' : 1-δ/2 < simpleProb n r (fun p => P (pairGraph p)) := by
    rw [simpleProb,pairing_conditional hn P]
    exact h₁
  change 1-δ/2 < simpleProb n r Q at h₂
  change 1-δ < simpleProb n r T
  linarith only [h₅,ht',h₂]

/-- Transfer under any coupling, including on varying probability spaces.
Only the simple pairing marginal and agreement on the prefix are needed. -/
theorem logarithmic_coupling_transfer (hr : 3 ≤ r) (hc : 0 < c)
    (hu : c < 1 / Real.log ((r : ℝ)-1))
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (p : ∀ n, Ω n → Pairing n r) (z : ∀ n, Ω n → ℕ → ℝ)
    (hp : ∀ᶠ n : ℕ in atTop, ∀ P : Pairing n r → Prop,
      (μ n).real {ω | P (p n ω)} = simpleProb n r P)
    (ha : Tendsto (fun n => (μ n).real
      {ω | ¬ ∀ k, k ≤ logCut c n → z n ω k = circuitCount (p n ω) k}) atTop (𝓝 0))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, 1-δ < (μ n).real
      {ω | prefixDistance (logCut c n) (p n ω) (z n ω) ≤ K * prefixRate n (logCut c n)} := by
  obtain ⟨K,hK,hg⟩ := logarithmic_inventory hr hc hu (by positivity : 0 < δ/2)
  refine ⟨K,hK,?_⟩
  filter_upwards [hp,hg,ha.eventually (gt_mem_nhds (by positivity : 0 < δ/2))] with n hn h₁ h₂
  let P := fun x : Pairing n r => inventoryDistance (logCut c n) x ≤ K * prefixRate n (logCut c n)
  let G := {ω | prefixDistance (logCut c n) (p n ω) (z n ω) ≤ K * prefixRate n (logCut c n)}
  let E := {ω | ¬ ∀ k, k ≤ logCut c n → z n ω k = circuitCount (p n ω) k}
  have hi : {ω | P (p n ω)} ⊆ G ∪ E := by
    intro ω hx
    by_cases hω : ∀ k, k ≤ logCut c n → z n ω k = circuitCount (p n ω) k
    · left
      change prefixDistance _ _ _ ≤ _
      rw [prefixDistance_congr hω]
      exact hx
    · exact Or.inr hω
  have hh : simpleProb n r P ≤ (μ n).real G + (μ n).real E := by
    rw [← hn P]
    exact (measureReal_mono hi).trans (measureReal_union_le _ _)
  change 1-δ/2 < simpleProb n r P at h₁
  change (μ n).real E < δ/2 at h₂
  change 1-δ < (μ n).real G
  linarith only [h₁,h₂,hh]

end Virial.RandomMatching
