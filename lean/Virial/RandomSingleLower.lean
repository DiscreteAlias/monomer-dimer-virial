import Virial.RandomSinglePerturbation

/-!
# Lower bound on the precision of a single report

The same reporting rule works for two different models. A short-cycle
absence event has positive limiting mass in each of the Poisson laws.
-/
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse
open Estimation

variable {n r T : ℕ} {S : ℝ} {l : Filter ℕ}

theorem zero_event (a : Means) (T : ℕ) :
    0 < eventMass (productLaw a T) {0} := by
  have hh : eventMass (productLaw a T) {0} = (productLaw a T).mass 0 := by
    unfold eventMass
    rw [tsum_eq_single 0]
    · rw [Set.indicator_of_mem (Set.mem_singleton _)]
    intro x hx
    rw [Set.indicator_of_notMem (show x ∉ ({0} : Set (Fin T → ℕ)) from hx)]
  rw [hh]
  simp only [productLaw, Inventory.productMass]
  apply prod_pos
  intro i _
  simp [Stein.Smoothing.mass, Real.exp_pos]

theorem zero_circuits {p : Pairing n r} (hp : SimplePair p) (hv : inventory p T = 0)
    (d : ℕ) (hd : d ≤ T) : circuitCount p d = 0 := by
  unfold circuitCount
  rw [← Inventory.graphCycles_card hp]
  by_cases h : 4 ≤ d ∧ Even d
  · obtain ⟨_,j,hj⟩ := h
    let i : Fin T := ⟨j-1, by omega⟩
    have ha := congrFun hv i
    unfold inventory at ha
    rw [show 2*(i.val+1) = d by unfold i; dsimp; omega] at ha
    change (Inventory.graphCycles (pairGraph p) d).card = 0 at ha
    rw [ha, Nat.cast_zero]
  · let i : Fin (T+1) := ⟨d,by omega⟩
    have h₁ : (Inventory.graphCycles (pairGraph p) d).card = 0 :=
      Inventory.graphObserved_zero (pairGraph p) i h
    rw [h₁, Nat.cast_zero]

def ZeroInput (P : (n : ℕ) → Law (Pairing n r)) (T : ℕ) (l : Filter ℕ) :=
  Tendsto (fun n => failClean (P n) T) l (𝓝 0) ∧
  ∃ (a : Means) (δ : ℕ → ℝ), Tendsto δ l (𝓝 0) ∧
    ∀ᶠ n in l, NearLaw (P n) (fun p => inventory p T) (productLaw a T) (δ n)

theorem quiet_mass {P : (n : ℕ) → Law (Pairing n r)} {k : ℕ → ℕ}
    (ht : TightMass P k S l) (hi : ZeroInput P T l) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ᶠ n in l, ε ≤ eventMass (P n) {p | Quiet p (k n) T S C} := by
  obtain ⟨hc,a,δ,hδ,ha⟩ := hi
  let ε := eventMass (productLaw a T) {0} / 4
  have he : 0 < ε := div_pos (zero_event a T) (by norm_num)
  obtain ⟨C,hC,hw⟩ := ht ε he
  refine ⟨C,ε,hC,he,?_⟩
  filter_upwards [ha, hw, hc.eventually (gt_mem_nhds he), hδ.eventually (gt_mem_nhds he)]
    with n h₀ h₁ h₂ h₃
  let F := {p : Pairing n r | ¬ (SimplePair p ∧ Clean p T)}
  let B := {p : Pairing n r | C < Inverse.mass (loopCoeff p) (k n) S}
  let E := {p : Pairing n r | Quiet p (k n) T S C}
  let Z := (fun p : Pairing n r => inventory p T) ⁻¹' {0}
  have hz : Z ⊆ E ∪ (F ∪ B) := by
    intro p hp
    by_cases hh : p ∈ F ∪ B
    · exact Or.inr hh
    simp only [F, B, Set.mem_union, Set.mem_setOf_eq, not_or, not_not, not_lt] at hh
    exact Or.inl ⟨hh.1.1, hh.1.2, zero_circuits hh.1.1 hp, hh.2⟩
  have hu : eventMass (P n) Z ≤ eventMass (P n) E + (eventMass (P n) F + eventMass (P n) B) :=
    (error_union _ hz).trans (add_le_add le_rfl (error_union _ Set.Subset.rfl))
  have hd : -(δ n) ≤ eventMass (P n) Z - eventMass (productLaw a T) {0} :=
    (abs_le.mp (h₀ {0})).1
  change eventMass (P n) F < ε at h₂
  change eventMass (P n) B < ε at h₁
  change ε ≤ eventMass (P n) E
  have hn : eventMass (productLaw a T) {0} = 4 * ε := by unfold ε; ring
  linarith


def report (n r k : ℕ) (τ : ℝ) (p : Pairing n r) :=
  commonRound (ordered n r k 0) τ (observation p k)

theorem report_valid {τ : ℝ} (hτ : 0 ≤ τ) (p : Pairing n r) (k : ℕ) :
    |report n r k τ p - observation p k| ≤ τ * observation p k :=
  commonRound_valid hτ (Nat.cast_nonneg _)

theorem report_atom {P : (n : ℕ) → Law (Pairing n r)} {k : ℕ → ℕ} {τ : ℕ → ℝ}
    (hr : 3 ≤ r) (hl : l ≤ atTop) (hS : 1 ≤ S)
    (hk : Tendsto (fun n => (k n:ℝ)/n) l (𝓝 0))
    (ht : TightMass P k S l) (hi : ZeroInput P T l)
    (hb : ∀ᶠ n in l, ((k n:ℝ)/n)^T ≤ τ n ∧ τ n ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in l,
      ε ≤ eventMass (P n) {p | report n r (k n) (τ n) p = ordered n r (k n) 0} := by
  obtain ⟨C,ε,hC,he,hq⟩ := quiet_mass ht hi
  have hs := ((scale_zero hr hl hk).const_mul S).eventually
    (gt_mem_nhds (show S * 0 < 1 by simp))
  have hu := tail_within_tolerance T (C*S^(T+1)) hk
    (Eventually.of_forall (fun n => by positivity)) (hb.mono fun _ hn => hn.1)
  refine ⟨ε,he,?_⟩
  filter_upwards [hq,hs,sublinear_range hr hl hk,hb,hu] with n hw hx hd hτ hv
  refine hw.trans (eventMass_mono _ ?_)
  intro p hp
  have hbase := (ordered_falls hr hd.1 hd.2.1).pos 0 (Nat.zero_le _)
  exact commonRound_hits hbase (le_trans (by positivity) hτ.1) hτ.2
    ((quiet_bound hr hd.1 hd.2.1 hS (le_of_lt hx) hC.le hd.2.2.2 hp).trans hv)

/-- A bounded precision subsequence of common admissible sizes prevents
simultaneous consistency, even for arbitrary decisions on the report. -/
theorem precision_impossible [l.NeBot] {K : Type*} {a b : K} (hab : a ≠ b) {U : ℝ}
    {P Q : (n : ℕ) → Law (Pairing n r)} {k : ℕ → ℕ} {τ : ℕ → ℝ}
    (hr : 3 ≤ r) (hl : l ≤ atTop) (hS : 1 ≤ S) (hU : 1 ≤ U)
    (hk : Tendsto (fun n => (k n:ℝ)/n) l (𝓝 0))
    (ht : TightMass P k S l) (hu : TightMass Q k U l)
    (hi : ZeroInput P T l) (hj : ZeroInput Q T l)
    (hb : ∀ᶠ n in l, ((k n:ℝ)/n)^T ≤ τ n ∧ τ n ≤ 1)
    (test : ℕ → ℝ → K) :
    ¬(Tendsto (fun n => eventMass (P n) {p | test n (report n r (k n) (τ n) p) ≠ a}) l (𝓝 0) ∧
      Tendsto (fun n => eventMass (Q n) {p | test n (report n r (k n) (τ n) p) ≠ b}) l (𝓝 0)) := by
  obtain ⟨ε,hε,hp⟩ := report_atom hr hl hS hk ht hi hb
  obtain ⟨δ,hδ,hq⟩ := report_atom hr hl hU hk hu hj hb
  apply no_joint_consistency (lt_min hε hδ)
  apply Eventually.frequently
  filter_upwards [hp,hq] with n hn hm
  exact common_report_obstruction (P n) (Q n) (report n r (k n) (τ n)) (report n r (k n) (τ n))
    (ordered n r (k n) 0) (test n) hab ((min_le_left _ _).trans hn) ((min_le_right _ _).trans hm)

end Virial.RandomMatching.Inverse
