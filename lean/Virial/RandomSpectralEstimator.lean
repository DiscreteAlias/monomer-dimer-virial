import Mathlib

/-!
# Pointwise estimation from discrete experiments

A finite list is used at each size. Its members can share a label, e.g. the
characteristic polynomial of a hidden graph. An error means reporting a different
label. The pairwise assumption concerns only distinct labels, and the law
approximation only needs to hold at the true index.
-/

noncomputable section

open Filter Topology

namespace Virial.RandomMatching.Inverse.Estimation

/-- A discrete law on the observation space, which may change with the size. -/
structure Law (X : Type*) where
  mass : X → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : HasSum mass 1

variable {X : Type*}

def jointRoot (p q : Law X) (x : X) : ℝ :=
  Real.sqrt (p.mass x) * Real.sqrt (q.mass x)

def affinity (p q : Law X) : ℝ :=
  ∑' x, jointRoot p q x

theorem jointRoot_nonneg (p q : Law X) (x : X) : 0 ≤ jointRoot p q x :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem jointRoot_le (p q : Law X) (x : X) :
    jointRoot p q x ≤ (1 / 2 : ℝ) * (p.mass x + q.mass x) := by
  unfold jointRoot
  nlinarith [Real.sq_sqrt (p.nonneg x), Real.sq_sqrt (q.nonneg x),
    sq_nonneg (Real.sqrt (p.mass x) - Real.sqrt (q.mass x))]

theorem affinity_hasSum (p q : Law X) : HasSum (jointRoot p q) (affinity p q) := by
  have hs := ((p.total.add q.total).mul_left (1 / 2 : ℝ)).summable
  exact (Summable.of_nonneg_of_le (jointRoot_nonneg p q) (jointRoot_le p q) hs).hasSum

theorem affinity_nonneg (p q : Law X) : 0 ≤ affinity p q :=
  tsum_nonneg (jointRoot_nonneg p q)

theorem affinity_le_one (p q : Law X) : affinity p q ≤ 1 := by
  have hv := hasSum_le (jointRoot_le p q) (affinity_hasSum p q)
    ((p.total.add q.total).mul_left (1 / 2 : ℝ))
  norm_num at hv
  exact hv

/-- The square root of the unnormalized prior mass 4^(-i). -/
def weight (i : ℕ) : ℝ := ((1 : ℝ) / 2) ^ i

theorem weight_pos (i : ℕ) : 0 < weight i := by
  unfold weight
  positivity

theorem weight_summable : Summable weight := summable_geometric_two

/-- Maximizing the weighted square root is equivalent to maximizing the
weighted likelihood with the squared weights. -/
def score (p : ℕ → Law X) (x : X) (i : ℕ) : ℝ :=
  weight i * Real.sqrt ((p i).mass x)

def selectIndex (p : ℕ → Law X) (s : Finset ℕ) (x : X) : ℕ :=
  if hs : s.Nonempty then (s.exists_max_image (score p x) hs).choose else 0

theorem selectIndex_spec (p : ℕ → Law X) (s : Finset ℕ) (x : X) (hs : s.Nonempty) :
    selectIndex p s x ∈ s ∧ ∀ i ∈ s, score p x i ≤ score p x (selectIndex p s x) := by
  rw [selectIndex, dif_pos hs]
  exact (s.exists_max_image (score p x) hs).choose_spec

theorem pointwise_comparison (p : ℕ → Law X) (x : X) (h i : ℕ)
    (hwin : score p x h ≤ score p x i) :
    weight h * (p h).mass x ≤ weight i * jointRoot (p h) (p i) x := by
  calc
    _ = score p x h * Real.sqrt ((p h).mass x) := by
      rw [score, mul_assoc, Real.mul_self_sqrt ((p h).nonneg x)]
    _ ≤ score p x i * Real.sqrt ((p h).mass x) :=
      mul_le_mul_of_nonneg_right hwin (Real.sqrt_nonneg _)
    _ = _ := by unfold score jointRoot; ring

variable {K : Type*} [DecidableEq K]

def loss (label : ℕ → K) (p : ℕ → Law X) (s : Finset ℕ) (h : ℕ) (x : X) : ℝ :=
  if label (selectIndex p s x) = label h then 0 else (p h).mass x

def risk (label : ℕ → K) (p : ℕ → Law X) (s : Finset ℕ) (h : ℕ) : ℝ :=
  ∑' x, loss label p s h x

theorem loss_nonneg (label : ℕ → K) (p : ℕ → Law X) (s : Finset ℕ) (h : ℕ) (x : X) :
    0 ≤ loss label p s h x := by
  unfold loss
  split
  · exact le_rfl
  · exact (p h).nonneg x

theorem risk_nonneg (label : ℕ → K) (p : ℕ → Law X) (s : Finset ℕ) (h : ℕ) :
    0 ≤ risk label p s h :=
  tsum_nonneg (loss_nonneg label p s h)

theorem loss_hasSum (label : ℕ → K) (p : ℕ → Law X) (s : Finset ℕ) (h : ℕ) :
    HasSum (loss label p s h) (risk label p s h) := by
  have hle : ∀ x, loss label p s h x ≤ (p h).mass x := by
    intro x
    unfold loss
    split
    · exact (p h).nonneg x
    · exact le_rfl
  exact (Summable.of_nonneg_of_le (loss_nonneg label p s h) hle (p h).total.summable).hasSum

def penalty (label : ℕ → K) (h i : ℕ) : ℝ :=
  if label i = label h then 0 else weight i

theorem penalty_nonneg (label : ℕ → K) (h i : ℕ) : 0 ≤ penalty label h i := by
  unfold penalty
  split
  · exact le_rfl
  · exact (weight_pos i).le

/-- The finite union bound, with a sum of pairwise affinities. No positivity
of the individual masses is required. -/
theorem finite_risk_bound (label : ℕ → K) (p : ℕ → Law X) (s : Finset ℕ) (h : ℕ)
    (hh : h ∈ s) :
    weight h * risk label p s h ≤
      ∑ i ∈ s, penalty label h i * affinity (p h) (p i) := by
  have hs : HasSum
      (fun x => ∑ i ∈ s, penalty label h i * jointRoot (p h) (p i) x)
      (∑ i ∈ s, penalty label h i * affinity (p h) (p i)) := by
    apply hasSum_sum
    intro i _
    exact (affinity_hasSum (p h) (p i)).mul_left (penalty label h i)
  refine hasSum_le ?_ ((loss_hasSum label p s h).mul_left (weight h)) hs
  intro x
  have hpos : ∀ i ∈ s, 0 ≤ penalty label h i * jointRoot (p h) (p i) x :=
    fun i _ => mul_nonneg (penalty_nonneg label h i) (jointRoot_nonneg _ _ _)
  by_cases he : label (selectIndex p s x) = label h
  · simp only [loss, if_pos he, mul_zero]
    exact Finset.sum_nonneg hpos
  · obtain ⟨hmem, hmax⟩ := selectIndex_spec p s x ⟨h, hh⟩
    refine le_trans ?_ (Finset.single_le_sum hpos hmem)
    simp only [loss, penalty, if_neg he]
    exact pointwise_comparison p x h _ (hmax h hh)

/-- Passage from an arbitrary moving finite list to a countable catalogue.
Distinct fixed labels have vanishing affinity with the true law. -/
theorem pointwise_consistency {Xn : ℕ → Type*} {l : Filter ℕ}
    (label : ℕ → K) (p : (n : ℕ) → ℕ → Law (Xn n)) (s : ℕ → Finset ℕ) (h : ℕ)
    (hh : ∀ᶠ n in l, h ∈ s n)
    (hsep : ∀ i, label i ≠ label h →
      Tendsto (fun n => affinity (p n h) (p n i)) l (𝓝 0)) :
    Tendsto (fun n => risk label (p n) (s n) h) l (𝓝 0) := by
  let f : ℕ → ℕ → ℝ := fun n i => penalty label h i * affinity (p n h) (p n i)
  have hnon : ∀ n i, 0 ≤ f n i := fun n i =>
    mul_nonneg (penalty_nonneg label h i) (affinity_nonneg _ _)
  have hle : ∀ n i, f n i ≤ weight i := by
    intro n i
    by_cases he : label i = label h
    · simp only [f, penalty, if_pos he, zero_mul]
      exact (weight_pos i).le
    · simp only [f, penalty, if_neg he]
      exact mul_le_of_le_one_right (weight_pos i).le (affinity_le_one _ _)
  have hpt : ∀ i, Tendsto (fun n => f n i) l (𝓝 0) := by
    intro i
    by_cases he : label i = label h
    · simp only [f, penalty, if_pos he, zero_mul]
      exact tendsto_const_nhds
    · simpa only [f, mul_zero] using (hsep i he).const_mul (penalty label h i)
  have hnorm : ∀ᶠ n in l, ∀ i, ‖f n i‖ ≤ weight i := by
    exact Eventually.of_forall (fun n i => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnon n i)]
      exact hle n i)
  have hlim : Tendsto (fun n => ∑' i, f n i) l (𝓝 0) := by
    simpa only [tsum_zero] using
      (tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => (0 : ℝ))
        weight_summable hpt hnorm)
  have hlim' : Tendsto (fun n => (∑' i, f n i) / weight h) l (𝓝 0) := by
    simpa only [zero_div] using hlim.div_const (weight h)
  refine squeeze_zero' (Eventually.of_forall (fun n => risk_nonneg label (p n) (s n) h)) ?_ hlim'
  filter_upwards [hh] with n hn
  rw [le_div_iff₀ (weight_pos h), mul_comm]
  have hsum : Summable (f n) :=
    Summable.of_nonneg_of_le (hnon n) (hle n) weight_summable
  exact (finite_risk_bound label (p n) (s n) h hn).trans
    (hsum.sum_le_tsum (s n) (fun i _ => hnon n i))

/-- It is enough to control the event error of the decoded experiment under
the true law, even when the number of competing labels is unbounded. -/
theorem decoded_consistency {Xn : ℕ → Type*} {l : Filter ℕ}
    (label : ℕ → K) (p : (n : ℕ) → ℕ → Law (Xn n)) (s : ℕ → Finset ℕ) (h : ℕ)
    (hh : ∀ᶠ n in l, h ∈ s n)
    (hsep : ∀ i, label i ≠ label h →
      Tendsto (fun n => affinity (p n h) (p n i)) l (𝓝 0))
    {actual discrepancy : ℕ → ℝ}
    (hact : ∀ n, 0 ≤ actual n)
    (hdom : ∀ᶠ n in l, actual n ≤ risk label (p n) (s n) h + discrepancy n)
    (hdisc : Tendsto discrepancy l (𝓝 0)) :
    Tendsto actual l (𝓝 0) := by
  have hlim := (pointwise_consistency label p s h hh hsep).add hdisc
  rw [zero_add] at hlim
  exact squeeze_zero' (Eventually.of_forall hact) hdom hlim

end Virial.RandomMatching.Inverse.Estimation
