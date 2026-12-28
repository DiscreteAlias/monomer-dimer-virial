import Virial.RandomFixedCounts
import Virial.RandomLogCoupling

/-!
# Weak convergence of every fixed vector of logarithmic coefficients

The convergence in law is the finite-prefix consequence of Vine's
process limit. Here the coefficient estimate and the all-event count
bound give it directly. We use the continuity-set formulation. The
boundary of the test set may meet vectors of zero Poisson mass.
-/

noncomputable section
open Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inventory

variable {m n r : ℕ}

abbrev Prefix (m : ℕ) := Fin (m+1) → ℝ

def samplePrefix (r m : ℕ) (A : Adj n) : Prefix m :=
  fun i => coeff n (logError r A) i.val

def poissonPrefix (r : ℕ) (z : Vector m) : Prefix m :=
  fun i => cycleTarget r (extend z) i.val

theorem samplePrefix_bound (p : Pairing n r) {l : ℕ} (hm : m ≤ l) :
    dist (samplePrefix r m (pairGraph p)) (poissonPrefix r (observed m p)) ≤
      inventoryDistance l p := by
  have hn : 0 ≤ inventoryDistance l p := truncMass_nonneg _ _
  refine (dist_pi_le_iff hn).mpr fun i => ?_
  rw [Real.dist_eq]
  have h : prefixDistance m p (extend (observed m p)) = inventoryDistance m p :=
    prefixDistance_congr (extend_observed p)
  refine le_trans ?_ (show inventoryDistance m p ≤ inventoryDistance l p from truncMass_mono hm _)
  rw [← h]
  exact abs_le_truncMass (Nat.le_of_lt_succ i.isLt)
    (fun j => coeff n (sampleLog p) j - cycleTarget r (extend (observed m p)) j)

def stableTest (P : Prefix m → Prop) (x : Prefix m) (a : ℝ) : Prop :=
  ∀ y, dist y x ≤ a → (P y ↔ P x)

theorem stability_limit (hr : 3 ≤ r) (P : Prefix m → Prop)
    (hP : ∀ v : Vector m, 0 < poisson r m v →
      ∀ᶠ y in 𝓝 (poissonPrefix r v), P y ↔ P (poissonPrefix r v))
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => poissonEvent r (fun v => stableTest P (poissonPrefix r v) (a n)))
      atTop (𝓝 1) := by
  let F := fun n (v : Vector m) =>
    if stableTest P (poissonPrefix r v) (a n) then poisson r m v else 0
  have hs := poisson_total hr m
  rw [← hs.tsum_eq]
  refine tendsto_tsum_of_dominated_convergence (f := F) (g := poisson r m)
    hs.summable ?_ ?_
  · intro v
    refine tendsto_const_nhds.congr' ?_
    rcases (poisson_nonneg hr v).eq_or_lt with hv | hv
    · exact Eventually.of_forall fun n => by simp only [F, ← hv, ite_self]
    obtain ⟨d,hd,h⟩ := Metric.eventually_nhds_iff.mp (hP v hv)
    filter_upwards [ha.eventually (gt_mem_nhds hd)] with n hn
    exact (if_pos (show stableTest P (poissonPrefix r v) (a n) from
      fun y hy => h (hy.trans_lt hn))).symm
  · refine Eventually.of_forall fun n v => ?_
    have h := poisson_nonneg hr v
    unfold F
    split
    · rw [Real.norm_eq_abs, abs_of_nonneg h]
    · rw [norm_zero]
      exact h

/-- For each event whose boundary contains no positive-mass target
point, the graph probability converges to the Poisson probability.
The cutoff m is fixed and includes coordinates zero through m. -/
theorem fixed_prefix_law (hr : 3 ≤ r) (hm : 2 ≤ m) (P : Prefix m → Prop)
    (hP : ∀ v : Vector m, 0 < poisson r m v →
      ∀ᶠ y in 𝓝 (poissonPrefix r v), P y ↔ P (poissonPrefix r v)) :
    Tendsto (fun n => fraction n r (fun A => P (samplePrefix r m A))) atTop
      (𝓝 (poissonEvent r (fun v => P (poissonPrefix r v)))) := by
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hp := Real.log_pos (by linarith : 1 < (r:ℝ)-1)
  obtain ⟨c,hc,hu⟩ := exists_between (by positivity : (0:ℝ) < 1 / Real.log ((r:ℝ)-1))
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hd : 0 < ε/5 := by positivity
  obtain ⟨K,_,hK⟩ := logarithmic_inventory hr hc hu hd
  let a := fun n => K * prefixRate n (logCut c n)
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa only [a,prefixRate,mul_zero] using (logCut_pow_div hc 4).const_mul K
  have hs := (stability_limit hr P hP ha).eventually (lt_mem_nhds (sub_lt_self _ hd))
  filter_upwards [eventually_ge_atTop r,hK,hs,fixed_event_bound hr hm hd,
    (logCut_grows hc).eventually (eventually_ge_atTop m)] with n hn h₁ h₂ h₃ h₄
  let A := fun p : Pairing n r => P (samplePrefix r m (pairGraph p))
  let Q := fun v : Vector m => P (poissonPrefix r v)
  let B := fun p : Pairing n r => Q (observed m p)
  let R := fun v : Vector m => stableTest P (poissonPrefix r v) (a n)
  let E := fun p : Pairing n r => A p ↔ B p
  have h₅ := simpleProb_inter_le hn (fun p => inventoryDistance (logCut c n) p ≤ a n)
    (fun p => R (observed m p)) E
    (fun p _ hx hy => hy _ ((samplePrefix_bound p h₄).trans hx))
  have h₆ := simpleProb_inter_le hn E A B (fun _ _ h => h.mp)
  have h₇ := simpleProb_inter_le hn E B A (fun _ _ h => h.mpr)
  have h₈ := (abs_lt.mp (h₃ R)).1
  have h₉ : |simpleProb n r B - poissonEvent r Q| < ε/5 := h₃ Q
  rw [abs_lt] at h₉
  change 1-ε/5 < simpleProb n r (fun p => inventoryDistance (logCut c n) p ≤ a n) at h₁
  change 1-ε/5 < poissonEvent r R at h₂
  rw [Real.dist_eq, ← pairing_conditional hn]
  change |simpleProb n r A - poissonEvent r Q| < ε
  rw [abs_lt]
  constructor <;> linarith only [h₁,h₂,h₅,h₆,h₇,h₈,h₉.1,h₉.2,he]

end Virial.RandomMatching.Inventory
