import Virial.RandomSingleRecovery

/-!
# The two-sided detection criterion on the actual observation space
-/
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse
open Estimation

variable {n r k m : ℕ} {l : Filter ℕ}

def prefer {X : Type*} (p q : Law X) := {x | q.mass x ≤ p.mass x}

theorem prefer_bound {X : Type*} (p q : Law X) :
    eventMass p (prefer p q)ᶜ + eventMass q (prefer p q) ≤ affinity p q := by
  refine hasSum_le ?_ ((eventMass_hasSum _ _).add (eventMass_hasSum _ _)) (affinity_hasSum p q)
  intro x
  unfold jointRoot
  by_cases h : x ∈ prefer p q
  · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (show x ∉ (prefer p q)ᶜ from fun he => he h),
      zero_add]
    exact (Real.mul_self_sqrt (q.nonneg x)).symm.le.trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _))
  · rw [Set.indicator_of_notMem h, Set.indicator_of_mem (show x ∈ (prefer p q)ᶜ from h), add_zero]
    exact (Real.mul_self_sqrt (p.nonneg x)).symm.le.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_of_not_ge h)) (Real.sqrt_nonneg _))

theorem decision_transfer {S δ : ℝ} {μ : Means}
    (P : Law (Pairing n r)) (E : Set (Fin m → ℕ)) (hr : 3 ≤ r) (hk : k ≤ n) (hm : 2*m ≤ k)
    (hg : 0 < gap n r k) (hS : 1 ≤ S) (hs : S*scale n r k ≤ 1)
    (ha : NearLaw P (fun p => inventory p m) (productLaw μ m) δ) :
    eventMass P {p | readCount n r k m (observation p k) ∈ E} ≤
      eventMass (productLaw μ m) E + δ + eventMass P {p | ¬ Good p k m S (observation p k)} := by
  have hu : eventMass P ((fun p => inventory p m) ⁻¹' E) ≤ eventMass (productLaw μ m) E + δ :=
    sub_le_iff_le_add'.mp (abs_le.mp (ha E)).2
  refine (error_union P ?_).trans (add_le_add hu le_rfl)
  intro p hp
  by_cases h : Good p k m S (observation p k)
  · obtain ⟨hp',hc,he⟩ := h
    change readCount n r k m (observation p k) ∈ E at hp
    rw [readCount_eq hr hk hp' hc hm hg hS hs he] at hp
    exact Or.inl hp
  · exact Or.inr h

def tests (P Q : (n : ℕ) → Law (Pairing n r)) (k : ℕ → ℕ) (l : Filter ℕ) :=
  ∃ A : ℕ → Set ℝ, Tendsto (fun n =>
    eventMass (P n) {p | observation p (k n) ∉ A n} +
    eventMass (Q n) {p | observation p (k n) ∈ A n}) l (𝓝 0)

/-- Short-order assumptions. Only positivity uses the moment and price bounds. -/
structure ShortInput (P : (n : ℕ) → Law (Pairing n r)) (μ : Means) (k : ℕ → ℕ)
    (l : Filter ℕ) (S : ℝ) (δ : ℕ → ℝ) : Prop where
  base : 1 ≤ S
  tight : TightMass P k S l
  cheap : Tendsto (fun n => price S n r (k n) (k n / 2)) l (𝓝 0)
  clean : Tendsto (fun n => failClean (P n) (k n)) l (𝓝 0)
  small : Tendsto δ l (𝓝 0)
  near : ∀ᶠ n in l, NearLaw (P n) (fun p => inventory p (k n / 2)) (productLaw μ (k n / 2)) (δ n)

variable {P Q : (n : ℕ) → Law (Pairing n r)} {k' : ℕ → ℕ} {μ ν : Means} {S U : ℝ}
  {δ η : ℕ → ℝ}

def cost (P : (n : ℕ) → Law (Pairing n r)) (k : ℕ → ℕ) (S : ℝ) (n : ℕ) :=
  eventMass (P n) {p | ¬ Good p (k n) (k n / 2) S (observation p (k n))}

theorem ShortInput.cost_zero (hp : ShortInput P μ k' l S δ)
    (hr : 3 ≤ r) (hl : l ≤ atTop) (hk : Tendsto (fun n => (k' n:ℝ)/n) l (𝓝 0)) :
    Tendsto (cost P k' S) l (𝓝 0) := by
  refine good_exact P k' (fun n => k' n / 2) hr hp.base ?_ hp.tight ?_ hp.cheap
  · filter_upwards [sublinear_range hr hl hk] with n hn
    exact ⟨hn.1,by omega,hn.2.1⟩
  · refine squeeze_zero' (Eventually.of_forall fun _ => event_nonneg _ _) ?_ hp.clean
    refine Eventually.of_forall fun n => eventMass_mono _ ?_
    intro p h hn
    exact h ⟨hn.1, fun d hd => hn.2 d (by change d ≤ 2*(k' n / 2) at hd; omega)⟩


/-- The two directions use different deterministic maps. A vanishing sum
of errors can be attained exactly when the cycle affinity vanishes. -/
theorem test_iff [l.NeBot] (hr : 3 ≤ r) (hl : l ≤ atTop) (hg : Tendsto k' l atTop)
    (hk : Tendsto (fun n => (k' n:ℝ)/n) l (𝓝 0))
    (hp : ShortInput P μ k' l S δ) (hq : ShortInput Q ν k' l U η) :
    tests P Q k' l ↔ ¬ Summable (energy μ ν) := by
  constructor
  · rintro ⟨A,hA⟩ h
    obtain ⟨ε,he,hb⟩ := matching_obstruction μ ν h
    have hh := hA.add (((hp.clean.add hq.clean).add hp.small).add hq.small)
    simp only [zero_add] at hh
    obtain ⟨n,hn,hd,hu,hv⟩ := ((hh.eventually (gt_mem_nhds he)).and
      ((sublinear_range hr hl hk).and (hp.near.and hq.near))).exists
    exact (not_le.mpr hn) (hb (P n) (Q n) hr hd.1 le_rfl hu hv (A n))
  · intro h
    let m := fun n => k' n / 2
    let E := fun n => prefer (productLaw μ (m n)) (productLaw ν (m n))
    have hm : Tendsto m l atTop := by
      refine tendsto_atTop.2 fun j => ?_
      filter_upwards [tendsto_atTop.1 hg (2*j)] with n hn
      unfold m
      omega
    have ht : Tendsto (fun m => affinity (productLaw μ m) (productLaw ν m)) atTop (𝓝 0) := by
      simp only [product_affinity]
      have hu := (not_summable_iff_tendsto_nat_atTop_of_nonneg
        (f := energy μ ν) (fun j => sq_nonneg _)).mp h
      apply Real.tendsto_exp_atBot.comp
      refine tendsto_atBot.2 fun c => ?_
      filter_upwards [tendsto_atTop.1 hu (-2*c)] with j hj
      change -(∑ i ∈ range j, energy μ ν i) / 2 ≤ c
      linarith
    have hu := (ht.comp hm).add ((hp.small.add (hp.cost_zero hr hl hk)).add
      (hq.small.add (hq.cost_zero hr hl hk)))
    simp only [zero_add] at hu
    refine ⟨fun n => readCount n r (k' n) (m n) ⁻¹' E n,
      squeeze_zero' (Eventually.of_forall fun _ =>
        add_nonneg (event_nonneg _ _) (event_nonneg _ _)) ?_ hu⟩
    have hs (A : ℝ) := ((scale_zero hr hl hk).const_mul A).eventually
      (gt_mem_nhds (show A * 0 < 1 by simp))
    filter_upwards [sublinear_range hr hl hk,hp.near,hq.near,hs S,hs U]
      with n hd h₁ h₂ h₃ h₄
    have hh : 2*m n ≤ k' n := by unfold m; omega
    have H := decision_transfer (P n) (E n)ᶜ hr hd.1 hh hd.2.1 hp.base (le_of_lt h₃) h₁
    have G := decision_transfer (Q n) (E n) hr hd.1 hh hd.2.1 hq.base (le_of_lt h₄) h₂
    refine (add_le_add H G).trans ?_
    refine le_trans ?_ (add_le_add (prefer_bound (productLaw μ (m n)) (productLaw ν (m n))) le_rfl)
    unfold E cost m
    exact le_of_eq (by ring)

theorem spectral_test_iff [l.NeBot] (hr : 3 ≤ r) (hl : l ≤ atTop)
    (hg : Tendsto k' l atTop) (hk : Tendsto (fun n => (k' n:ℝ)/n) l (𝓝 0))
    {a : ℝ} (ha : 0 ≤ a) {H G : Profile ((r:ℝ)-1) a} (hd : H.adj ≠ G.adj)
    (hp : ShortInput P H.means k' l S δ) (hq : ShortInput Q G.means k' l U η) :
    tests P Q k' l ↔
      ∃ z ∈ Profile.changed H G, Real.sqrt ((r:ℝ)-1) ≤ a * Real.sqrt ‖z‖ := by
  have hpos : 0 < (r:ℝ)-1 := by
    have : (3:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  rw [test_iff hr hl hg hk hp hq]
  constructor
  · intro hn
    by_contra! he
    exact hn (Profile.summable_of_hidden hpos ha hd he)
  · intro hv hs
    have ht := (Profile.phase_transition hpos ha hd).mpr hv
    simp only [product_affinity] at ht
    have hh := hs.hasSum.tendsto_sum_nat
    exact (Real.exp_pos _).ne' (tendsto_nhds_unique ((hh.neg.div_const (2:ℝ)).rexp) ht)

end Virial.RandomMatching.Inverse
