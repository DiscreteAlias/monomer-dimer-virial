import Virial.RandomSpectralEstimator

/-!
# Precision on common admissible sizes

A pair of bases can only constrain a precision schedule at sizes admissible
for both.  The candidate list therefore uses divisibility and a fallback.
A separate obstruction constructs a single reporting rule usable under
either law and proves a lower bound for arbitrary tests of that report.
-/

noncomputable section

open Filter Topology

namespace Virial.RandomMatching.Inverse.Estimation

/-- Least compatible index, with an arbitrary output at impossible sizes. -/
def fallback (valid : ℕ → Prop) : ℕ := by
  classical
  exact if h : ∃ i, valid i then Nat.find h else 0

theorem fallback_spec {valid : ℕ → Prop} {h : ℕ} (hh : valid h) :
    valid (fallback valid) ∧ fallback valid ≤ h := by
  classical
  have hex : ∃ i, valid i := ⟨h, hh⟩
  rw [fallback, dif_pos hex]
  exact ⟨Nat.find_spec hex, Nat.find_min' hex hh⟩

/-- Always retain the least compatible index. If the truncated list is
nonempty, this index is already present. -/
def candidateList (valid : ℕ → Prop) (cap : ℕ) : Finset ℕ := by
  classical
  exact insert (fallback valid) ((Finset.range (cap + 1)).filter valid)

theorem candidateList_mem {valid : ℕ → Prop} {cap i : ℕ} :
    i ∈ candidateList valid cap ↔ i = fallback valid ∨ (i ≤ cap ∧ valid i) := by
  classical
  simp only [candidateList, Finset.mem_insert, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff]

theorem candidateList_nonempty (valid : ℕ → Prop) (cap : ℕ) :
    (candidateList valid cap).Nonempty :=
  ⟨fallback valid, candidateList_mem.mpr (Or.inl rfl)⟩

variable {K : Type*} {l : Filter ℕ}

/-- These are precisely the sizes at which a wrong label can be selected. -/
def competingSizes (label : ℕ → K) (valid : ℕ → ℕ → Prop) (cap : ℕ → ℕ) (h : ℕ) :
    Set ℕ :=
  {n | ∃ i ∈ candidateList (valid n) (cap n), label i ≠ label h}

/-- The cap diverges where a competing label is possible, even if the cap
does not diverge along all sizes of the true model. -/
theorem cap_tendsto_on_competing (label : ℕ → K) (valid : ℕ → ℕ → Prop)
    (cap : ℕ → ℕ) (h : ℕ) (hh : ∀ᶠ n in l, valid n h)
    (hpair : ∀ i, label i ≠ label h → ∀ t, ∀ᶠ n in l, valid n i → t ≤ cap n) :
    Tendsto cap (l ⊓ principal (competingSizes label valid cap h)) atTop := by
  classical
  refine tendsto_atTop.2 ?_
  intro t
  let indices := Finset.range (max t h + 1)
  have hfin : ∀ᶠ n in l, ∀ i ∈ indices, label i ≠ label h → valid n i → t ≤ cap n := by
    refine (eventually_all_finset indices).2 ?_
    intro i _
    by_cases hd : label i = label h
    · exact Eventually.of_forall (fun _ hne => (hne hd).elim)
    · exact (hpair i hd t).mono (fun _ hi _ => hi)
  rw [eventually_inf_principal]
  filter_upwards [hh, hfin] with n hn hbound
  intro hcomp
  obtain ⟨i, hi, hne⟩ := hcomp
  by_cases hdone : t ≤ cap n
  · exact hdone
  · have hi' : i ≤ max t h ∧ valid n i := by
      rcases candidateList_mem.mp hi with hfb | ⟨hsmall, hadm⟩
      · rw [hfb]
        exact ⟨(fallback_spec hn).2.trans (le_max_right _ _), (fallback_spec hn).1⟩
      · have hit : i ≤ t := hsmall.trans (le_of_lt (lt_of_not_ge hdone))
        exact ⟨hit.trans (le_max_left _ _), hadm⟩
    exact hbound i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi'.1)) hne hi'.2

/-- A rule returning a label from the list necessarily succeeds outside
the competing sizes, with no hypothesis on the observed data. -/
theorem forced_label {X : Type*} (label : ℕ → K) (valid : ℕ → ℕ → Prop)
    (cap : ℕ → ℕ) (h n : ℕ) (p : ℕ → Law X) (x : X)
    (hn : n ∉ competingSizes label valid cap h) :
    label (selectIndex p (candidateList (valid n) (cap n)) x) = label h := by
  by_contra he
  exact hn ⟨_, (selectIndex_spec p _ x (candidateList_nonempty (valid n) (cap n))).1, he⟩

/-- Localize the pointwise consistency argument to sizes admitting a wrong
label. The two statistical inputs are needed only when the cap diverges. -/
theorem precision_consistency [DecidableEq K] {Xn : ℕ → Type*}
    (label : ℕ → K) (valid : ℕ → ℕ → Prop) (cap : ℕ → ℕ) (h : ℕ)
    (p : (n : ℕ) → ℕ → Law (Xn n))
    (hh : ∀ᶠ n in l, valid n h)
    (hpair : ∀ i, label i ≠ label h → ∀ t, ∀ᶠ n in l, valid n i → t ≤ cap n)
    {actual discrepancy : ℕ → ℝ}
    (hnon : ∀ n, 0 ≤ actual n)
    (hforced : ∀ n, n ∉ competingSizes label valid cap h → actual n = 0)
    (hdom : ∀ᶠ n in l, actual n ≤
      risk label (p n) (candidateList (valid n) (cap n)) h + discrepancy n)
    (hsep : ∀ g : Filter ℕ, g ≤ l → Tendsto cap g atTop → ∀ i, label i ≠ label h →
      Tendsto (fun n => affinity (p n h) (p n i)) g (𝓝 0))
    (hdisc : ∀ g : Filter ℕ, g ≤ l → Tendsto cap g atTop →
      Tendsto discrepancy g (𝓝 0)) :
    Tendsto actual l (𝓝 0) := by
  let g := l ⊓ principal (competingSizes label valid cap h)
  have hgl : g ≤ l := inf_le_left
  have hcap : Tendsto cap g atTop := cap_tendsto_on_competing label valid cap h hh hpair
  have hinc : ∀ᶠ n in g, h ∈ candidateList (valid n) (cap n) := by
    filter_upwards [hh.filter_mono hgl, tendsto_atTop.1 hcap h] with n hn ht
    exact candidateList_mem.mpr (Or.inr ⟨ht, hn⟩)
  have hlim : Tendsto actual g (𝓝 0) :=
    decoded_consistency label p (fun n => candidateList (valid n) (cap n)) h
      hinc (hsep g hgl hcap) hnon (hdom.filter_mono hgl) (hdisc g hgl hcap)
  rw [Metric.tendsto_nhds] at hlim ⊢
  intro ε hε
  have hlocal : ∀ᶠ n in l, n ∈ competingSizes label valid cap h → dist (actual n) 0 < ε :=
    eventually_inf_principal.mp (hlim ε hε)
  filter_upwards [hlocal] with n hn
  by_cases ha : n ∈ competingSizes label valid cap h
  · exact hn ha
  · rw [hforced n ha, dist_self]
    exact hε

section Obstruction

variable {X Y Z : Type*}

def eventMass (p : Law X) (E : Set X) : ℝ :=
  ∑' x, E.indicator p.mass x

theorem eventMass_hasSum (p : Law X) (E : Set X) :
    HasSum (E.indicator p.mass) (eventMass p E) := by
  have hnn : ∀ x, 0 ≤ E.indicator p.mass x := by
    intro x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      exact p.nonneg x
    · simp only [Set.indicator_of_notMem hx, le_refl]
  have hle : ∀ x, E.indicator p.mass x ≤ p.mass x := by
    intro x
    by_cases hx : x ∈ E
    · simp only [Set.indicator_of_mem hx, le_refl]
    · rw [Set.indicator_of_notMem hx]
      exact p.nonneg x
  exact (Summable.of_nonneg_of_le hnn hle p.total.summable).hasSum

theorem eventMass_mono (p : Law X) {E F : Set X} (hef : E ⊆ F) :
    eventMass p E ≤ eventMass p F := by
  refine hasSum_le ?_ (eventMass_hasSum p E) (eventMass_hasSum p F)
  intro x
  by_cases hx : x ∈ E
  · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem (hef hx), le_refl]
  · rw [Set.indicator_of_notMem hx]
    by_cases hy : x ∈ F
    · rw [Set.indicator_of_mem hy]
      exact p.nonneg x
    · simp only [Set.indicator_of_notMem hy, le_refl]

/-- A common atom enforces a nonzero error for any deterministic test. -/
theorem common_report_obstruction (p : Law X) (q : Law Y)
    (obs₀ : X → Z) (obs₁ : Y → Z) (z : Z) (test : Z → K) {a b : K}
    (hab : a ≠ b) {ε : ℝ}
    (hp : ε ≤ eventMass p {x | obs₀ x = z})
    (hq : ε ≤ eventMass q {y | obs₁ y = z}) :
    ε ≤ eventMass p {x | test (obs₀ x) ≠ a} ∨
    ε ≤ eventMass q {y | test (obs₁ y) ≠ b} := by
  by_cases ht : test z = a
  · right
    refine hq.trans (eventMass_mono q ?_)
    intro y hy
    change obs₁ y = z at hy
    change test (obs₁ y) ≠ b
    rwa [hy, ht]
  · left
    refine hp.trans (eventMass_mono p ?_)
    intro x hx
    change obs₀ x = z at hx
    change test (obs₀ x) ≠ a
    rwa [hx]

/-- The same reporting function is used under both hypotheses. -/
def commonRound (base tol m : ℝ) : ℝ :=
  if |base - m| ≤ tol * m then base else m

theorem commonRound_valid {base tol m : ℝ} (ht : 0 ≤ tol) (hm : 0 ≤ m) :
    |commonRound base tol m - m| ≤ tol * m := by
  unfold commonRound
  split
  · assumption
  · rw [sub_self, abs_zero]
    exact mul_nonneg ht hm

theorem commonRound_hits {base tol m : ℝ} (hb : 0 < base)
    (ht : 0 ≤ tol) (ht' : tol ≤ 1)
    (hclose : |m / base - 1| ≤ tol / 2) :
    commonRound base tol m = base := by
  have he : m / base - 1 = (m - base) / base := by
    rw [sub_div, div_self hb.ne']
  rw [he, abs_div, abs_of_pos hb, div_le_iff₀ hb] at hclose
  have hm : base / 2 ≤ m := by
    nlinarith [(abs_le.mp hclose).1, mul_le_mul_of_nonneg_right ht' hb.le]
  unfold commonRound
  apply if_pos
  rw [abs_sub_comm]
  nlinarith [mul_le_mul_of_nonneg_left hm ht]

/-- Worst-case relative error can realize a common report if each law
has enough mass close to the same positive reference count. -/
theorem relative_error_obstruction (p : Law X) (q : Law Y)
    (m₀ : X → ℝ) (m₁ : Y → ℝ) (test : ℝ → K) {a b : K} (hab : a ≠ b)
    {base tol ε : ℝ} (hb : 0 < base) (ht : 0 ≤ tol) (ht' : tol ≤ 1)
    (hp : ε ≤ eventMass p {x | |m₀ x / base - 1| ≤ tol / 2})
    (hq : ε ≤ eventMass q {y | |m₁ y / base - 1| ≤ tol / 2}) :
    ε ≤ eventMass p {x | test (commonRound base tol (m₀ x)) ≠ a} ∨
    ε ≤ eventMass q {y | test (commonRound base tol (m₁ y)) ≠ b} := by
  refine common_report_obstruction p q (fun x => commonRound base tol (m₀ x))
    (fun y => commonRound base tol (m₁ y)) base test hab ?_ ?_
  · exact hp.trans (eventMass_mono p (fun _ hx => commonRound_hits hb ht ht' hx))
  · exact hq.trans (eventMass_mono q (fun _ hy => commonRound_hits hb ht ht' hy))

/-- A tail one power smaller than the tolerance eventually suffices to
produce the common atom, independently of the rate of dilution. -/
theorem tail_within_tolerance {x tol : ℕ → ℝ} (t : ℕ) (A : ℝ)
    (hx : Tendsto x l (𝓝 0)) (hn : ∀ᶠ n in l, 0 ≤ x n)
    (ht : ∀ᶠ n in l, x n ^ t ≤ tol n) :
    ∀ᶠ n in l, A * x n ^ (t + 1) ≤ tol n / 2 := by
  have hz : Tendsto (fun n => A * x n) l (𝓝 0) := by
    simpa only [mul_zero] using hx.const_mul A
  have hsmall : ∀ᶠ n in l, A * x n < 1 / 2 :=
    hz.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hn, ht, hsmall] with n hn' ht' hs
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right hs.le (pow_nonneg hn' t)]

theorem no_joint_consistency {e₀ e₁ : ℕ → ℝ} {ε : ℝ} (he : 0 < ε)
    (hbad : ∃ᶠ n in l, ε ≤ e₀ n ∨ ε ≤ e₁ n) :
    ¬(Tendsto e₀ l (𝓝 0) ∧ Tendsto e₁ l (𝓝 0)) := by
  rintro ⟨h₀, h₁⟩
  apply hbad
  filter_upwards [h₀.eventually (gt_mem_nhds he), h₁.eventually (gt_mem_nhds he)] with n h0 h1
  rintro (ha | hb)
  · exact (not_le.mpr h0) ha
  · exact (not_le.mpr h1) hb

end Obstruction

end Virial.RandomMatching.Inverse.Estimation
