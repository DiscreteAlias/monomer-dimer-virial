import Virial.RandomInventoryCoupling
import Virial.RandomPoissonInventory
import Virial.RandomLogCoupling
import Virial.RandomSwitch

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
  apply congrArg (fun x : ℝ => x / ((eventSet univ (@SimplePair n r)).card : ℝ))
  apply congrArg (fun s : Finset (Pairing n r) => (s.card : ℝ))
  ext p
  simp only [mem_filter]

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
  obtain ⟨J,h₀,h₁,h₂,h₃⟩ := couple (ε := ε) (@observed n r m) simpleMass (poisson r m)
    simpleMass_nonneg (simpleMass_total hrn) (poisson_nonneg hr) (poisson_total hr m)
    (fun S hs => by
      have hs' : S ⊆ univ.image (@observed n r m) := by
        intro z hz
        simpa only [Finset.mem_image] using hs hz
      refine le_trans (le_of_eq ?_) (ht S hs')
      rw [← simpleMass_event]
      refine congrArg (fun a : ℝ => a - ∑ z ∈ S, poisson r m z) ?_
      refine sum_congr rfl fun p _ => ?_
      by_cases h : observed m p ∈ S <;> simp [h])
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

end Virial.RandomMatching.Inventory

/-!
# Conditioning the growing count vector on simplicity

A parallel pair is precisely a circuit with two edges. In the independent
Poisson vector, conditioning its coordinate to be zero leaves the product
of the remaining masses. The error after conditioning is bounded by twice
the raw event error divided by the probability of simplicity.
-/

namespace Virial.RandomMatching.Inventory
open Stein.Smoothing

variable {n r m : ℕ} {c : ℝ}

private theorem single_filter (x : Fin n × Fin r) (i : Fin n) :
    ({x} : EdgeSet n r).filter (fun y => y.1 = i) = if x.1 = i then {x} else ∅ := by
  ext y
  by_cases hy : y = x
  · subst y
    by_cases h : x.1 = i <;> simp [h]
  · by_cases h : x.1 = i <;> simp [h,hy]

private theorem eligible_pair {x y : Fin n × Fin r} (h : x ≠ y) :
    Eligible {x,y} ↔ x.1 = y.1 := by
  constructor
  · intro he
    by_contra hn
    apply he x.1
    simp [filter_insert,single_filter,Ne.symm hn]
  · intro he i
    by_cases hi : y.1 = i
    · rw [filter_eq_self.mpr (by
        intro z hz
        rcases mem_insert.mp hz with h'|h'
        · rw [h',he,hi]
        · rw [mem_singleton.mp h',hi]),card_pair h]
      decide
    · simp [filter_insert,single_filter,he,hi]

theorem simple_iff_two (p : Pairing n r) :
    SimplePair p ↔ (circuits p 2).card = 0 := by
  constructor
  · intro hp
    by_contra hn
    obtain ⟨s,hs⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
    obtain ⟨hc,h⟩ := mem_circuits.mp hs
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
    have hl := (eligible_pair hxy).mp h.1.1
    have hh := h.1.2
    rw [image_insert,image_singleton] at hh
    have hr := (eligible_pair (p.injective.ne hxy)).mp hh
    rcases x with ⟨a,i⟩
    rcases y with ⟨b,j⟩
    change a = b at hl
    subst b
    exact hxy (Prod.ext rfl (hp a hr))
  · intro h x i j he
    by_contra hn
    have hd : (x,i) ≠ (x,j) := fun hh => hn (congrArg Prod.snd hh)
    have hc : ClosedRows p {(x,i),(x,j)} := by
      refine ⟨(eligible_pair hd).mpr rfl,?_⟩
      rw [image_insert,image_singleton]
      exact (eligible_pair (p.injective.ne hd)).mpr he
    have hm : {(x,i),(x,j)} ∈ circuits p 2 := by
      refine mem_circuits.mpr ⟨card_pair hd,hc,⟨(x,i),by simp⟩,?_⟩
      intro t ht ht' htne
      apply eq_of_subset_of_card_le ht
      rw [card_pair hd]
      have h₁ : t.card ≠ 1 := by
        intro h'
        obtain ⟨z,rfl⟩ := card_eq_one.mp h'
        exact ht'.1 z.1 (by rw [single_filter,if_pos rfl,card_singleton])
      have := card_pos.mpr htne
      omega
    exact (card_pos.mpr ⟨_,hm⟩).ne' h

def rawParameter (r i : ℕ) : ℝ :=
  if i = 2 then ((r:ℝ)-1)^2/2 else parameter r i

def rawPoisson (r m : ℕ) : Vector m → ℝ :=
  productMass fun i => rawParameter r i.val

def zeroMass (r : ℕ) := Real.exp (-(((r:ℝ)-1)^2/2))

def two (hm : 2 ≤ m) : Fin (m+1) := ⟨2,Nat.lt_succ_of_le hm⟩

theorem raw_zero_mass (r : ℕ) (hm : 2 ≤ m) (z : Vector m) :
    (if z (two hm) = 0 then rawPoisson r m z else 0) = zeroMass r * poisson r m z := by
  let i := two hm
  let f := fun j : Fin (m+1) => mass (rawParameter r j.val) (z j)
  let g := fun j : Fin (m+1) => mass (parameter r j.val) (z j)
  have h : (∏ j ∈ univ.erase i, f j) = ∏ j ∈ univ.erase i, g j := by
    refine prod_congr rfl fun j hj => ?_
    have hji : j.val ≠ 2 := fun hv => (mem_erase.mp hj).1 (Fin.ext hv)
    simp only [f,g,rawParameter,if_neg hji]
  change (if z i = 0 then ∏ j, f j else 0) = zeroMass r * ∏ j, g j
  rw [← mul_prod_erase univ f (mem_univ i),← mul_prod_erase univ g (mem_univ i),h]
  have hi : i.val = 2 := rfl
  by_cases hz : z i = 0
  · simp [f,g,hi,hz,rawParameter,parameter,mass,zeroMass]
  · have hg : g i = 0 := by
      have hp : parameter r i.val = 0 := by norm_num [hi,parameter]
      simp [g,hp,mass,zero_pow hz]
    rw [if_neg hz,hg,zero_mul,mul_zero]

def RawBound (n r m : ℕ) (ε : ℝ) : Prop :=
  ∀ P : Vector m → Prop, |pairingFraction n r (fun p => P (observed m p)) -
    ∑' z, if P z then rawPoisson r m z else 0| ≤ ε

theorem zero_event (hm : 2 ≤ m) {ε : ℝ} (ht : RawBound n r m ε) (P : Vector m → Prop) :
    |pairingFraction n r (fun p => SimplePair p ∧ P (observed m p)) -
      zeroMass r * ∑' z, if P z then poisson r m z else 0| ≤ ε := by
  have h := ht (fun z => z (two hm) = 0 ∧ P z)
  have h₁ : (fun p : Pairing n r => observed m p (two hm) = 0 ∧ P (observed m p)) =
      (fun p => SimplePair p ∧ P (observed m p)) := by
    funext p
    simp only [simple_iff_two,observed,two]
  have h₂ : (fun z : Vector m => @ite ℝ (z (two hm) = 0 ∧ P z) (Classical.propDecidable _)
      (rawPoisson r m z) 0) =
      fun z => zeroMass r * (if P z then poisson r m z else 0) := by
    funext z
    by_cases hp : P z
    · simpa only [hp,and_true,if_true] using raw_zero_mass r hm z
    · simp [hp]
  rw [h₁,h₂,tsum_mul_left] at h
  exact h

theorem condition_events (hr : 3 ≤ r) (hm : 2 ≤ m) (hrn : r ≤ n)
    {ε : ℝ} (ht : RawBound n r m ε) :
    CountBound n r m (2*ε / pairingFraction n r SimplePair) := by
  have hd := simplicity_pos hrn
  have h₀ := zero_event hm ht (fun _ => True)
  simp only [and_true, if_true, (poisson_total hr m).tsum_eq, mul_one] at h₀
  intro S _
  have h := zero_event hm ht (fun z => z ∈ S)
  have hv : HasSum (fun z => @ite ℝ (z ∈ S) (Classical.propDecidable _) (poisson r m z) 0)
      (∑ z ∈ S, poisson r m z) := by
    have ha : ∑ z ∈ S, @ite ℝ (z ∈ S) (Classical.propDecidable _) (poisson r m z) 0 =
        ∑ z ∈ S, poisson r m z :=
      sum_congr rfl fun z hz => if_pos hz
    rw [← ha]
    exact hasSum_sum_of_ne_finset_zero fun z hz => if_neg hz
  rw [hv.tsum_eq] at h
  have hq : (∑ z ∈ S, poisson r m z) ≤ 1 :=
    sum_le_hasSum S (fun z _ => poisson_nonneg hr z) (poisson_total hr m)
  have hn : 0 ≤ ∑ z ∈ S, poisson r m z := sum_nonneg fun z _ => poisson_nonneg hr z
  have hε := (abs_nonneg _).trans h₀
  have hx := (mul_le_mul_of_nonneg_right (abs_le.mp h₀).1 hn)
  have hy := mul_le_of_le_one_right hε hq
  unfold simpleProb
  rw [sub_le_iff_le_add,div_le_iff₀ hd,add_mul,div_mul_cancel₀ _ hd.ne']
  linarith only [hx,hy,(abs_le.mp h).2]

theorem countBound_of_raw (hr : 3 ≤ r) (hc : 0 < c)
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (ht : ∀ᶠ n in atTop, RawBound n r (logCut c n) (ε n)) :
    ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, CountBound n r (logCut c n) (d n) := by
  obtain ⟨a,ha,hs⟩ := simplicity_floor (by omega : 0 < r)
  refine ⟨fun n => 2*ε n/a,?_,?_⟩
  · simpa only [mul_zero,zero_div] using (he.const_mul 2).div_const a
  · filter_upwards [eventually_ge_atTop r,ht,hs,(logCut_grows hc).eventually
      (eventually_ge_atTop 2)] with n hn h₁ h₂ hm
    have h₃ := condition_events hr hm hn h₁
    have hε : 0 ≤ ε n := (abs_nonneg _).trans (h₁ (fun _ => True))
    intro S hS
    exact (h₃ S hS).trans (div_le_div_of_nonneg_left (by positivity) ha h₂)

end Virial.RandomMatching.Inventory

/-!
# Adjusting the means of independent Poisson coordinates

The mass with the coordinatewise smaller means, scaled by the exponential
of minus the total change, is a common lower bound for both products.
No infinite family of extra Poisson increments is required.
-/

namespace Virial.RandomMatching.Inventory
open Stein.Smoothing

variable {k : ℕ}

theorem poisson_minorant {a b D : Fin k → ℝ} (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i, b i ≤ a i) (hd : ∀ i, a i - b i ≤ D i) (z : Fin k → ℕ) :
    Real.exp (-(∑ i, D i)) * productMass b z ≤ productMass a z := by
  unfold productMass
  rw [← sum_neg_distrib,Real.exp_sum,← prod_mul_distrib]
  refine prod_le_prod (fun i _ => mul_nonneg (Real.exp_pos _).le (mass_nonneg (hb i) _)) ?_
  intro i _
  rw [mass,mass,← mul_assoc,← Real.exp_add]
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [hd i]))
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (hb i) (h i) _) (by positivity))
    (div_nonneg (pow_nonneg (hb i) _) (by positivity)) (Real.exp_pos _).le

private theorem event_sub {β : Type*} {f g u : β → ℝ}
    (hf : HasSum f 1) (hg : HasSum g 1) {t : ℝ} (hu : HasSum u t)
    (hf₀ : ∀ i, 0 ≤ f i) (hg₀ : ∀ i, 0 ≤ g i) (h : ∀ i, u i ≤ f i) (h' : ∀ i, u i ≤ g i)
    (P : β → Prop) :
    (∑' i, if P i then f i else 0) - (∑' i, if P i then g i else 0) ≤ 1 - t := by
  have hs (w : β → ℝ) (hw : HasSum w 1) (h₀ : ∀ i, 0 ≤ w i) :
      Summable (fun i => if P i then w i else 0) := by
    refine Summable.of_nonneg_of_le ?_ ?_ hw.summable
    · intro i
      split <;> simp [h₀]
    · intro i
      split <;> simp [h₀]
  refine hasSum_le ?_ (((hs f hf hf₀).hasSum).sub (hs g hg hg₀).hasSum) (hf.sub hu)
  intro i
  by_cases hi : P i
  · simpa only [hi,if_true] using sub_le_sub_left (h' i) (f i)
  · simpa only [hi,if_false,sub_self] using sub_nonneg.mpr (h i)

theorem product_event_bound {a b : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (P : (Fin k → ℕ) → Prop) :
    |(∑' z, if P z then productMass a z else 0) -
      (∑' z, if P z then productMass b z else 0)| ≤ ∑ i, |a i - b i| := by
  let d := fun i => |a i - b i|
  let c := fun i => min (a i) (b i)
  have hc (i : Fin k) : 0 ≤ c i := le_min (ha i) (hb i)
  have h₁ (i : Fin k) : a i - c i ≤ d i := by
    unfold c d
    rcases le_total (a i) (b i) with h|h
    · rw [min_eq_left h,sub_self]
      exact abs_nonneg _
    · rw [min_eq_right h]
      exact le_abs_self _
  have h₂ (i : Fin k) : b i - c i ≤ d i := by
    unfold c d
    rcases le_total (a i) (b i) with h|h
    · rw [min_eq_left h, abs_sub_comm]
      exact le_abs_self _
    · rw [min_eq_right h,sub_self]
      exact abs_nonneg _
  have ha' := poisson_minorant hc (fun i => min_le_left (a i) (b i)) h₁
  have hb' := poisson_minorant hc (fun i => min_le_right (a i) (b i)) h₂
  have ht := (productMass_total c hc).mul_left (Real.exp (-(∑ i, d i)))
  rw [mul_one] at ht
  have h₃ := event_sub (productMass_total a ha) (productMass_total b hb) ht
    (productMass_nonneg ha) (productMass_nonneg hb) ha' hb' P
  have h₄ := event_sub (productMass_total b hb) (productMass_total a ha) ht
    (productMass_nonneg hb) (productMass_nonneg ha) hb' ha' P
  have h₅ : 1 - Real.exp (-(∑ i, d i)) ≤ ∑ i, d i := by
    linarith only [Real.add_one_le_exp (-(∑ i, d i))]
  exact abs_sub_le_iff.mpr ⟨h₃.trans h₅,h₄.trans h₅⟩

end Virial.RandomMatching.Inventory

namespace Virial.RandomMatching.Inventory

variable {n r m : ℕ} {c : ℝ}

/-- The Poisson vector used by the approximation may have finite-size means.
The total change of the means is charged once. -/
theorem raw_of_means (hr : 3 ≤ r) (a : Fin (m+1) → ℝ) (ha : ∀ i, 0 ≤ a i)
    {b d : ℝ} (hd : (∑ i, |a i - rawParameter r i.val|) ≤ d)
    (ht : ∀ P : Vector m → Prop, |pairingFraction n r (fun p => P (observed m p)) -
      ∑' z, if P z then productMass a z else 0| ≤ b) :
    RawBound n r m (b+d) := by
  have h₀ (i : Fin (m+1)) : 0 ≤ rawParameter r i.val := by
    unfold rawParameter
    split
    · positivity
    · exact parameter_nonneg hr _
  intro P
  refine (abs_sub_le _ (∑' z, if P z then productMass a z else 0) _).trans ?_
  exact add_le_add (ht P) ((product_event_bound ha h₀ P).trans hd)

/-- The remaining input concerns only the unconditioned pairing, before
the graph restriction, the logarithm and the coefficient change of variables. -/
theorem logarithmic_poisson_of_pairing (hr : 3 ≤ r) (hc : 0 < c)
    (hu : c < 1 / Real.log ((r:ℝ)-1)) (C : ℝ)
    (ht : ∀ᶠ n in atTop, RawBound n r (logCut c n)
      (C * ((logCut c n:ℝ)^2 * ((r:ℝ)-1)^(logCut c n) / n))) :
    ∃ J : ∀ n, Table n r (logCut c n),
      (∀ᶠ n in atTop, Marginals (J n)) ∧
      ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
        1 - δ < goodMass (J n) (K * prefixRate n (logCut c n)) := by
  have hq : 1 < (r:ℝ)-1 := by
    have : (3:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have h := (logCut_geometric hc hq hu 2).const_mul C
  rw [mul_zero] at h
  obtain ⟨d,hd,hg⟩ := countBound_of_raw hr hc h ht
  obtain ⟨J,hJ,hK⟩ := logarithmic_poisson_of_counts hr hc hu hd hg
  exact ⟨J,hJ.mono (fun _ hj => hj.1),hK⟩

end Virial.RandomMatching.Inventory
