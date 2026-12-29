import Virial.RandomNoiseKernel
import Virial.RandomNoiseSymmetry
import Virial.RandomNoisePool

/-! Condition the joint approximation only after integrating over markings.
Coordinate zero counts unordered pairs of parallel edges. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {n r m : ℕ} {P : Law (Pairing n r)} {μ : Means} {mu2 δ : ℝ}

def withPairs (μ : Means) (mu2 : ℝ) (h : 0 ≤ mu2) : Means where
  rate i := if i = 0 then mu2 else μ.rate i
  nonneg i := by split; exact h; exact μ.nonneg i

def emptyPairs (hm : 0 < m) : Set (Fin m → ℕ) := {z | z ⟨0,hm⟩ = 0}
def simples (n r : ℕ) := {p : Pairing n r | SimplePair p}

theorem zero_product (hm : 0 < m) (hz : μ.rate 0 = 0) (hl : 0 ≤ mu2) (z : Fin m → ℕ) :
    (emptyPairs hm).indicator (productLaw (withPairs μ mu2 hl) m).mass z =
    Real.exp (-mu2) * (productLaw μ m).mass z := by
  let i : Fin m := ⟨0,hm⟩
  let f := fun j : Fin m => Stein.Smoothing.mass ((withPairs μ mu2 hl).rate j) (z j)
  let g := fun j : Fin m => Stein.Smoothing.mass (μ.rate j) (z j)
  have h : (∏ j ∈ univ.erase i, f j) = ∏ j ∈ univ.erase i, g j := by
    refine prod_congr rfl fun j hj => ?_
    have ne : j.val ≠ 0 := fun hv => (mem_erase.mp hj).1 (Fin.ext hv)
    simp only [f,g,withPairs,if_neg ne]
  rw [Set.indicator_apply]
  change (if z ∈ emptyPairs hm then ∏ j, f j else 0) = Real.exp (-mu2) * ∏ j, g j
  rw [← mul_prod_erase univ f (mem_univ i),← mul_prod_erase univ g (mem_univ i),h]
  have hi : i.val = 0 := rfl
  by_cases he : z i = 0
  · rw [if_pos (show z ∈ emptyPairs hm from he)]
    simp [he,f,g,hi,hz,withPairs,Stein.Smoothing.mass]
  · have hg : g i = 0 := by simp [g,hi,hz,Stein.Smoothing.mass,zero_pow he]
    rw [if_neg (show z ∉ emptyPairs hm from he),hg,zero_mul,mul_zero]

theorem zero_event (hm : 0 < m) (hz : μ.rate 0 = 0) (hl : 0 ≤ mu2) (E : Set (Fin m → ℕ)) :
    eventMass (productLaw (withPairs μ mu2 hl) m) (emptyPairs hm ∩ E) =
      Real.exp (-mu2) * eventMass (productLaw μ m) E := by
  rw [eventMass,eventMass,← tsum_mul_left]
  apply tsum_congr
  intro z
  by_cases he : z ∈ E
  · rw [Set.indicator_of_mem he]
    have hx : (emptyPairs hm ∩ E).indicator (productLaw (withPairs μ mu2 hl) m).mass z =
        (emptyPairs hm).indicator (productLaw (withPairs μ mu2 hl) m).mass z := by
      simp [Set.indicator,he]
    exact hx.trans (zero_product hm hz hl z)
  · simp [Set.indicator,he]

theorem joint (hm : 0 < m) (hz : μ.rate 0 = 0) (hl : 0 ≤ mu2)
    (ha : NearLaw P (fun p => counts p m) (productLaw (withPairs μ mu2 hl) m) δ)
    (E : Set (Fin m → ℕ)) :
    |eventMass P (simples n r ∩ ((fun p => inventory p m) ⁻¹' E)) -
       Real.exp (-mu2) * eventMass (productLaw μ m) E| ≤ δ := by
  have h := ha (emptyPairs hm ∩ E)
  rw [zero_event hm hz hl] at h
  have eq : ((fun p : Pairing n r => counts p m) ⁻¹' (emptyPairs hm ∩ E)) =
      simples n r ∩ ((fun p => inventory p m) ⁻¹' E) := by
    ext p
    have h₁ : counts p m ∈ emptyPairs hm ↔ SimplePair p :=
      (Inventory.simple_iff_two p).symm
    simp only [Set.mem_preimage,Set.mem_inter_iff,h₁,simples,Set.mem_setOf_eq]
    by_cases hp : SimplePair p
    · simp only [counts_eq hp]
    · simp [hp]
  rwa [eq] at h

theorem survival (hm : 0 < m) (hz : μ.rate 0 = 0) (hl : 0 ≤ mu2)
    (ha : NearLaw P (fun p => counts p m) (productLaw (withPairs μ mu2 hl) m) δ) :
    |eventMass P (simples n r) - Real.exp (-mu2)| ≤ δ := by
  have h := joint hm hz hl ha Set.univ
  have hu : eventMass (productLaw μ m) Set.univ = 1 := by
    simpa only [eventMass,Set.indicator_univ] using (productLaw μ m).total.tsum_eq
  simpa only [Set.preimage_univ,Set.inter_univ,hu,mul_one] using h

theorem conditioned (hm : 0 < m) (hz : μ.rate 0 = 0) (hl : 0 ≤ mu2)
    (ha : NearLaw P (fun p => counts p m) (productLaw (withPairs μ mu2 hl) m) δ)
    (hp : 0 < eventMass P (simples n r)) :
    NearLaw (condition P _ hp) (fun p => inventory p m) (productLaw μ m)
      (2*δ / eventMass P (simples n r)) := by
  intro E
  rw [condition_event,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_div_iff_of_pos_right hp]
  have h := joint hm hz hl ha E
  have hs := survival hm hz hl ha
  have he := prob_le (productLaw μ m) E
  have h₀ := event_nonneg (productLaw μ m) E
  have hd := (abs_nonneg _).trans hs
  have hb := mul_le_mul hs he h₀ hd
  rw [← abs_of_nonneg h₀,← abs_mul] at hb
  rw [mul_one] at hb
  rw [abs_le] at hb h ⊢
  constructor <;> linarith

end Virial.RandomMatching.Inverse.Noise
end

/-! Uniform incidence bounds and decoder cost after conditioning on simplicity. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {n r k : ℕ} {A U b : ℝ} {P : Law (Pairing n r)}

def simpleLaw (P : Law (Pairing n r)) : Law (Pairing n r) :=
  if h : 0 < eventMass P (simples n r) then condition P _ h else P

theorem simpleLaw_simple (h : 0 < eventMass P (simples n r)) : simple (simpleLaw P) := by
  intro p hp
  by_contra hn
  apply hp
  rw [simpleLaw,dif_pos h]
  simp [condition,simples,Set.indicator,hn]

theorem image_transfer (hA : 0 ≤ A) (hb : 0 < b) (hb' : b ≤ 1)
    (hp : b ≤ eventMass P (simples n r)) (hi : ImageBound P A k) :
    ImageBound (simpleLaw P) (A/b) k := by
  intro s t he hk
  by_cases hz : s.card = 0
  · simpa only [hz,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one] using
      prob_le (simpleLaw P) {p | s.image p = t}
  have hv := hb.trans_le hp
  rw [simpleLaw,dif_pos hv]
  refine (condition_le _ _ _ _).trans ?_
  refine (div_le_div_of_nonneg_right (hi s t he hk) hv.le).trans
    ((div_le_div_of_nonneg_left (by positivity) hb hp).trans ?_)
  conv_rhs => rw [show A/b/n = (A/n)/b by ring,div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    ((pow_le_pow_of_le_one hb.le hb' (show 1 ≤ s.card by omega)).trans_eq (pow_one _))

theorem clean_small (hA : 0 ≤ A) (hs : simple P) (hi : ImageBound P A (2*k))
    (h : Budget n r k A U) : failClean P k ≤ 28*U^7/n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.hn
  have hu := h.pos
  have hk : 2*k ≤ 4*k := by omega
  have hx := clean_bound h.hn hA hi (hk.trans h.order_le) hs
  refine (eventMass_mono _ ?_).trans (hx.trans ?_)
  · intro p hp hh
    exact hp ⟨hh.1,fun j hj => hh.2 j (by omega)⟩
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hn.le
  have hbase := zero_le_one.trans (one_base r hA)
  refine (mul_le_mul (h.size_le _ hk) ((pow_le_pow_right₀ (one_base r hA) hk).trans h.grow)
     (by positivity) hu.le).trans ?_
  rw [← sq]
  linarith [pow_le_pow_right₀ h.one (by decide : 2 ≤ 7),show 0 ≤ U^7 by positivity]

theorem price_small {S : ℝ} (hA : 0 ≤ A) (hS : 1 ≤ S) (hle : S ≤ A)
    (h : Budget n r k A U) (hx : scale n r k ≤ (k:ℝ)/n) (hy : 0 ≤ scale n r k) :
    price S n r k (k/2) ≤ 28*U^7/n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.hn
  have hu := h.pos
  have hs : 0 ≤ S := by linarith
  have hb : S ≤ base r A := by
    have ht : (1:ℝ) ≤ 2^r * 2^r := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    unfold base
    linarith [mul_le_mul_of_nonneg_right ht hA]
  have hg : S^(2*(k/2)) ≤ U :=
    ((pow_le_pow_left₀ hs hb _).trans (pow_le_pow_right₀ (one_base r hA)
      (show 2*(k/2) ≤ 4*k by omega))).trans h.grow
  refine (mul_le_mul hg (mul_le_mul (hle.trans h.types) hx hy hu.le)
    (mul_nonneg hs hy) hu.le).trans ?_
  rw [← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hn.le
  have ht := h.size_le k (by omega)
  nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ U^2 by positivity),
    pow_le_pow_right₀ h.one (by decide : 3 ≤ 7),show 0 ≤ U^7 by positivity]

end Virial.RandomMatching.Inverse.Noise
end

/-! Transfer a single unconditioned logarithmic cycle window to the two
statistical hypotheses needed for the actual one-count experiment. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {r : ℕ} {l : Filter ℕ} {k : ℕ → ℕ} {P : (n : ℕ) → Law (Pairing n r)}
  {μ : Means} {mu2 : ℝ}

def logRange (l : Filter ℕ) (k : ℕ → ℕ) (c : ℝ) :=
  ∀ᶠ n in l, (k n:ℝ) ≤ c * Real.log n

theorem restrict_range {a b : ℝ} (hl : l ≤ atTop) (hab : a ≤ b)
    (h : logRange l k a) : logRange l k b := by
  filter_upwards [h,(eventually_ge_atTop 1).filter_mono hl] with n hk hn
  exact hk.trans (mul_le_mul_of_nonneg_right hab (Real.log_nonneg (by exact_mod_cast hn)))

def RawWindow (P : (n : ℕ) → Law (Pairing n r)) (ρ : Means) (l : Filter ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ δ : ℕ → ℝ, Tendsto δ l (𝓝 0) ∧
    ∀ᶠ (n : ℕ) in l, ∀ m : ℕ, 0 < m → 2*(m:ℝ) ≤ c * Real.log n →
      NearLaw (P n) (fun p => counts p m) (productLaw ρ m) (δ n)

def Ready (P : (n : ℕ) → Law (Pairing n r)) (μ : Means) (l : Filter ℕ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ → ℕ, Tendsto k l atTop → logRange l k c →
    Tendsto (fun n => (k n:ℝ)/n) l (𝓝 0) ∧
      ∃ S δ, ShortInput P μ k l S δ

theorem budgets (hl : l ≤ atTop) {A : ℝ} (hA : 0 ≤ A)
    (h : logRange l k (radius r A / 2)) :
    ∀ᶠ n in l, ∃ U, Budget n r (k n) A U ∧ 28*U^7/n ≤ slack n := by
  have hn : ∀ᶠ n : ℕ in l, envelope r A ^ 42 ≤ (n:ℝ) :=
    (cast_top.mono_left hl).eventually (eventually_ge_atTop _)
  filter_upwards [hn,h] with n hn' hk
  exact ⟨_,window_budget hA rfl hn' (by unfold radius at hk; linarith)⟩

theorem sublinear (hl : l ≤ atTop) {A : ℝ} (hA : 0 ≤ A)
    (h : logRange l k (radius r A / 2)) : Tendsto (fun n => (k n:ℝ)/n) l (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ (slack_zero.mono_left hl)
  filter_upwards [budgets hl hA h] with n hu
  obtain ⟨U,b,hb⟩ := hu
  have ho := b.pos
  refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) hb
  linarith [b.size_le (k n) (by omega), show U ≤ U^7 from
    (pow_one U).symm.trans_le (pow_le_pow_right₀ b.one (by decide : 1 ≤ 7)),
    show 0 ≤ U^7 by positivity]

theorem transfer (hd : 3 ≤ r) (hl : l ≤ atTop) (hz : μ.rate 0 = 0) (hp : 0 ≤ mu2)
    (hs : ∃ A, 0 ≤ A ∧ ∀ᶠ n in l, RightSymmetry (P n) A)
    (hw : RawWindow P (withPairs μ mu2 hp) l) :
    Ready (fun n => simpleLaw (P n)) μ l := by
  obtain ⟨A,hA,hs⟩ := hs
  obtain ⟨c,hc,δ,hd',hw⟩ := hw
  let b := Real.exp (-mu2)/2
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1 := by
    unfold b
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp)]
  let T := A/b
  have ht : 0 ≤ T := div_nonneg hA hb.le
  have hAT : A ≤ T := le_div_iff₀ hb |>.mpr (mul_le_of_le_one_right hA hb')
  let S := 1 + 2 * growth r T
  have hs' : 1 ≤ S := by
    have h : 0 ≤ growth r T := by unfold growth; positivity
    unfold S; linarith
  have hu : 0 ≤ S := zero_le_one.trans hs'
  refine ⟨min c (min (radius r T / 2) (radius r S / 2)),
    lt_min hc (lt_min (half_pos (radius_pos r ht)) (half_pos (radius_pos r hu))),?_⟩
  intro k hg h
  have h₁ := restrict_range hl (min_le_left _ _) h
  have h₂ := restrict_range hl ((min_le_right _ _).trans (min_le_left _ _)) h
  have h₃ := restrict_range hl ((min_le_right _ _).trans (min_le_right _ _)) h
  have hk := sublinear hl ht h₂
  have hq : ∀ᶠ n in l, b ≤ eventMass (P n) (simples n r) ∧
      NearLaw (simpleLaw (P n)) (fun p => inventory p (k n / 2))
        (productLaw μ (k n / 2)) (2*δ n/b) := by
    filter_upwards [hd'.eventually (gt_mem_nhds hb),hw,h₁,tendsto_atTop.1 hg 2]
      with n he ha hlog hg'
    have hm : 0 < k n/2 := by omega
    have hm' : 2*((k n / 2:ℕ):ℝ) ≤ (k n:ℝ) := by exact_mod_cast Nat.mul_div_le (k n) 2
    have H := ha _ hm (hm'.trans hlog)
    have G := survival hm hz hp H
    have hpos : b ≤ eventMass (P n) (simples n r) := by
      unfold b at *
      linarith [(abs_le.mp G).1]
    refine ⟨hpos,?_⟩
    rw [simpleLaw,dif_pos (hb.trans_le hpos)]
    intro E
    have hd₀ := (abs_nonneg _).trans G
    exact (conditioned hm hz hp H (hb.trans_le hpos) E).trans
      (div_le_div_of_nonneg_left (by positivity) hb hpos)
  have hi : ∀ᶠ n in l, ImageBound (simpleLaw (P n)) T (2*k n) := by
    filter_upwards [hq,hs,budgets hl ht h₂] with n he hy hv
    obtain ⟨U,g,_⟩ := hv
    refine image_transfer hA hb hb' he.1 (hy.image_bound g.hn hA ?_)
    exact (mul_le_mul_of_nonneg_right hAT (by positivity)).trans (g.type_order ht (by omega))
  refine ⟨hk,S,fun n => 2*δ n/b,hs',?_,?_,?_,?_,hq.mono fun _ z => z.2⟩
  · refine sparse_tight ht ((sublinear_range hd hl hk).mono fun _ z => z.1) ?_ hs'
      (by unfold S; linarith)
    filter_upwards [hi,(eventually_ge_atTop 1).filter_mono hl] with n he hn
    exact ImageBound.sparse (P := simpleLaw (P n)) hn ht
      (fun s t eq he' => he s t eq (by omega))
  · have H := sublinear_range hd hl hk
    refine squeeze_zero' ?_ ?_ (slack_zero.mono_left hl)
    · filter_upwards [H] with n hn
      have hv := hn.2.2.1
      unfold price; positivity
    filter_upwards [budgets hl hu h₃,H] with n he hn
    obtain ⟨U,g,hg'⟩ := he
    exact (price_small hu hs' le_rfl g hn.2.2.2 hn.2.2.1).trans hg'
  · refine squeeze_zero' (Eventually.of_forall fun _ => event_nonneg _ _) ?_ (slack_zero.mono_left hl)
    filter_upwards [budgets hl ht h₂,hi,hq] with n he hn hq'
    obtain ⟨U,g,hg'⟩ := he
    exact (clean_small ht (simpleLaw_simple (hb.trans_le hq'.1)) hn g).trans hg'
  · simpa using (hd'.const_mul 2).div_const b

end Virial.RandomMatching.Inverse.Noise
end

/-! The count experiment under exact-size deletion, uniform bipartite
rematching and global conditioning. This reduction isolates the unconditioned
cycle law. The two sides have the same nominal retention. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open Bass
variable {r n : ℕ} {l : Filter ℕ} {F G : Base r} {a : ℝ}

def experiment (F : Base r) (hd : 3 ≤ r) (ha : 0 ≤ a) (n : ℕ) :=
  simpleLaw (before (canonical F hd n) ha)

theorem remains (P : Law (Pairing n r)) (ha : 0 ≤ a) (p : Pairing n r)
    (h : 0 < P.mass p) : 0 < (before P ha).mass p := by
  let Q := deletions n r _ (removed_le n r ha)
  obtain ⟨D,hD⟩ := atom Q
  have hv : 0 < (mix P (rematch D)).mass p :=
    sum_pos' (fun q _ => mul_nonneg (P.nonneg _) ((rematch D q).nonneg _))
      ⟨p,mem_univ _,mul_pos h ((rematch_support D p p).mpr (fun _ _ => rfl))⟩
  exact sum_pos' (fun d _ => mul_nonneg (Q.nonneg d) ((mix P (rematch d)).nonneg _))
    ⟨D,mem_univ _,mul_pos hD hv⟩

theorem positive (hd : 3 ≤ r) (ha : 0 ≤ a) (h : admissible F n) :
    0 < eventMass (before (canonical F hd n) ha) (simples n r) := by
  have he := (canonical_lift hd h).certified
  obtain ⟨N,D,u,v,hu,hsep,_⟩ := he.data
  obtain ⟨p,hp⟩ := atom (canonical F hd n)
  have hs : p ∈ simples n r := hu.simplePair hsep hp.ne'
  rw [eventMass,tsum_fintype]
  refine sum_pos' ?_ ⟨p,mem_univ _,?_⟩
  · intro x _
    by_cases hx : x ∈ simples n r
    · rw [Set.indicator_of_mem hx]; exact Law.nonneg _ _
    · rw [Set.indicator_of_notMem hx]
  · rw [Set.indicator_of_mem hs]
    exact remains _ ha _ hp

theorem sample (hd : 3 ≤ r) (ha : 0 ≤ a) (h : admissible F n) (E : Set (Pairing n r)) :
    eventMass (experiment F hd ha n) E =
    eventMass (before (canonical F hd n) ha) (simples n r ∩ E) /
      eventMass (before (canonical F hd n) ha) (simples n r) := by
  rw [experiment,simpleLaw,dif_pos (positive hd ha h),condition_event]

def pairRate (r : ℕ) (a : ℝ) := (1-a^2)*((r:ℝ)-1)^2/2

theorem rate_nonneg (r : ℕ) (ha : 0 ≤ a) (hu : a ≤ 1) : 0 ≤ pairRate r a :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ ha hu)) (sq_nonneg _)) (by norm_num)

def target (F : Base r) (hd : 3 ≤ r) (ha : 0 ≤ a) (hu : a ≤ 1) :=
  withPairs (F.profile hd ha hu).means _ (rate_nonneg r ha hu)

def Forward (F : Base r) (hd : 3 ≤ r) (ha : 0 ≤ a) (hu : a ≤ 1) (l : Filter ℕ) :=
  RawWindow (fun n => before (canonical F hd n) ha) (target F hd ha hu) l

theorem ready_of_forward (hd : 3 ≤ r) (hl : l ≤ atTop) (ha : 0 ≤ a) (hu : a ≤ 1)
    (hs : ∀ᶠ n in l, admissible F n) (hf : Forward F hd ha hu l) :
    Ready (experiment F hd ha) (F.profile hd ha hu).means l := by
  obtain ⟨A,hA,hb⟩ := (lift_cover (F := F) (law := canonical F hd) hl hd
    (hs.mono fun _ h => canonical_lift hd h)).blocks
  exact transfer (P := fun n => before (canonical F hd n) ha) hd hl rfl
    (rate_nonneg r ha hu) ⟨A,hA,hb.mono fun n h => raw_symmetry h.symmetry _ (removed_le n r ha)⟩ hf

theorem threshold_of_forward [l.NeBot] (hd : 3 ≤ r) (hl : l ≤ atTop)
    (ha : 0 ≤ a) (hu : a ≤ 1) (hne : F.characteristic ≠ G.characteristic)
    (hF : ∀ᶠ n in l, admissible F n) (hG : ∀ᶠ n in l, admissible G n)
    (p : Forward F hd ha hu l) (q : Forward G hd ha hu l) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ → ℕ, Tendsto k l atTop → logRange l k c →
      (tests (experiment F hd ha) (experiment G hd ha) k l ↔
        ∃ z ∈ Profile.changed (F.profile hd ha hu) (G.profile hd ha hu),
          Real.sqrt ((r:ℝ)-1) ≤ a * Real.sqrt ‖z‖) := by
  obtain ⟨c,hc,hp⟩ := ready_of_forward hd hl ha hu hF p
  obtain ⟨d,hc',hq⟩ := ready_of_forward hd hl ha hu hG q
  refine ⟨min c d,lt_min hc hc',?_⟩
  intro k hg hk
  obtain ⟨hk',S,δ,h₁⟩ := hp k hg (restrict_range hl (min_le_left _ _) hk)
  obtain ⟨_,U,η,h₂⟩ := hq k hg (restrict_range hl (min_le_right _ _) hk)
  exact spectral_test_iff hd hl hg hk' ha
    (mt (Base.characteristic_eq hd ha hu) hne) h₁ h₂

end Virial.RandomMatching.Inverse.Noise
end

/-! A Poisson bound for mixtures of typed matchings, before any simplicity
restriction. It suffices to control class sizes and the conditional means. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {n r m : ℕ} {A ε δ : ℝ} {P : Law (Pairing n r)} {ρ : Means}

theorem block_bound (hA : 0 ≤ A) (hP : Blocks P A)
    (hn : envelope r A ^ 42 ≤ (n:ℝ)) (hm : 2*(m:ℝ) ≤ radius r A * Real.log n)
    (hd : drift P ρ m ≤ ε) :
    NearLaw P (fun p => counts p m) (productLaw ρ m) (2*ε + slack n) := by
  obtain ⟨b,hb⟩ := window_budget hA rfl hn hm
  have hh : 2*m ≤ 4*m := by omega
  have hx := hP.symmetry.image_bound b.hn hA (b.type_order hA hh)
  intro E
  refine (poisson_bound hP ρ m E).trans ((comparison_le hP hA hx (hh.trans b.order_le) ρ).trans
    ((cost_le b hA hP ρ).trans ?_))
  exact add_le_add (by linarith) hb

theorem mix_abs {X : Type} [Fintype X] (R : Law X) (K : X → Law (Pairing n r))
    (E : Set (Pairing n r)) (u : ℝ) :
    |eventMass (mix R K) E - u| ≤ expectation R (fun x => |eventMass (K x) E - u|) := by
  rw [mix_event,expectation,expectation]
  conv_lhs => rw [← one_mul u,← Lift.total R, sum_mul]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (R.nonneg _)]

theorem mix_good {X : Type} [Fintype X] (R : Law X) (K : X → Law (Pairing n r))
    (bad : Set X) (hε : 0 ≤ ε) (hb : eventMass R bad ≤ δ)
    (h : ∀ x, x ∉ bad → NearLaw (K x) (fun p => counts p m) (productLaw ρ m) ε) :
    NearLaw (mix R K) (fun p => counts p m) (productLaw ρ m) (δ + ε) := by
  intro E
  refine (mix_abs R K _ _).trans ?_
  refine le_trans ?_ (add_le_add hb (le_refl ε))
  rw [exp_eq R bad,expectation,expectation]
  conv_rhs => rhs; rw [← one_mul ε,← Lift.total R,sum_mul]
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (R.nonneg _)
  split
  · apply le_trans _ (le_add_of_nonneg_right hε)
    rw [abs_le]
    constructor
    · linarith [event_nonneg (K x) ((fun p => counts p m) ⁻¹' E), prob_le (productLaw ρ m) E]
    · exact (sub_le_self _ (event_nonneg _ _)).trans (prob_le _ _)
  · next hx => rw [zero_add]; exact h x hx E

variable {X : Type} [Fintype X] [DecidableEq X]

theorem block_scatter {f : Stub n r → X} (p : Pairing n r) (h : large f A) :
    Blocks (scatter f p) A := by
  let e := Fintype.equivFin X
  let u := fun x => e (f x)
  let v := fun y => e (f (p.symm y))
  refine ⟨_,u,v,((fiber f p).card:ℝ)⁻¹,?_,?_⟩
  · intro y
    have he : (univ.filter fun z => v z = v y) =
        (univ.filter fun x => f x = f (p.symm y)).image p := by
      ext z
      simp only [mem_filter,mem_univ,true_and,mem_image,v,e.injective.eq_iff]
      exact ⟨fun hz => ⟨p.symm z,hz,p.apply_symm_apply z⟩,
        by rintro ⟨x,hx,rfl⟩; simpa using hx⟩
    rw [he,card_image_of_injective _ p.injective]
    exact h _
  · intro q
    have he : q ∈ fiber f p ↔ ∀ x, v (q x) = u x := by
      rw [mem_fiber]
      simp only [v,u,e.injective.eq_iff]
      exact ⟨fun h x => by simpa using (h (q x)).symm,
        fun h y => by simpa using (h (q.symm y)).symm⟩
    simp only [scatter,uniform,he]

theorem raw_pool {D N : ℕ} {u v : Stub n r → Fin D} (h : Uniform P u v N)
    (t : ℕ) (ht : t ≤ n*r) :
    raw P t ht = mix P (fun p => mix (deletions n r t ht) fun S => scatter (pooled u S) p) := by
  unfold raw
  simp_rw [pool_identity h]
  apply law_ext
  intro q
  simp only [mix,mul_sum, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_congr rfl fun S _ => mul_left_comm _ _ _

end Virial.RandomMatching.Inverse.Noise
end

/-! From conditional mean estimates to the joint Poisson window. The masks
with small classes or inaccurate means are charged their actual probability. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open Bass
variable {r n m d N : ℕ} {u v : Stub n r → Fin d} {P : Law (Pairing n r)}
  {A ε δ a : ℝ} {ρ : Means} {l : Filter ℕ} {F G : Base r}

def reliable (u : Stub n r → Fin d) (p : Pairing n r) (A : ℝ)
    (ρ : Means) (m : ℕ) (ε : ℝ) (D : EdgeSet n r) :=
  large (pooled u D) A ∧ drift (scatter (pooled u D) p) ρ m ≤ ε

theorem pooled_bound (h : Uniform P u v N)
    (t : ℕ) (ht : t ≤ n*r) (hA : 0 ≤ A) (he : 0 ≤ ε)
    (hn : envelope r A ^ 42 ≤ (n:ℝ)) (hm : 2*(m:ℝ) ≤ radius r A * Real.log n)
    (hd : ∀ p, P.mass p ≠ 0 → eventMass (deletions n r t ht)
      {S | ¬reliable u p A ρ m ε S} ≤ δ) :
    NearLaw (raw P t ht) (fun p => counts p m) (productLaw ρ m) (δ + (2*ε + slack n)) := by
  rw [raw_pool h]
  intro E
  refine (mix_abs _ _ _ _).trans (avg_le _ ?_)
  intro p hp
  apply mix_good _ _ _ (by unfold slack; positivity) (hd p hp) _ E
  intro S hS
  have hb : reliable u p A ρ m ε S := by exact not_not.mp hS
  exact block_bound hA (block_scatter p hb.1) hn hm hb.2

def MeanControl (F : Base r) (hd : 3 ≤ r) (ha : 0 ≤ a) (hu : a ≤ 1) (l : Filter ℕ) :=
  ∃ A c : ℝ, 0 ≤ A ∧ 0 < c ∧ ∃ ε δ : ℕ → ℝ, Tendsto ε l (𝓝 0) ∧ Tendsto δ l (𝓝 0) ∧
    ∀ᶠ n in l, ∃ (d N : ℕ) (u v : Stub n r → Fin d),
      Uniform (canonical F hd n) u v N ∧ 0 ≤ ε n ∧
      ∀ m : ℕ, 0 < m → 2*(m:ℝ) ≤ c * Real.log n →
      ∀ p, (canonical F hd n).mass p ≠ 0 →
        eventMass (deletions n r _ (removed_le n r ha))
          {S | ¬reliable u p A (target F hd ha hu) m (ε n) S} ≤ δ n

theorem forward_of_means (hd : 3 ≤ r) (hl : l ≤ atTop)
    (ha : 0 ≤ a) (hu : a ≤ 1) (h : MeanControl F hd ha hu l) : Forward F hd ha hu l := by
  obtain ⟨A,c,hA,hc,ε,δ,he,hδ,hw⟩ := h
  refine ⟨min c (radius r A),lt_min hc (radius_pos r hA),
    fun n => δ n + (2*ε n + slack n),?_,?_⟩
  · simpa using hδ.add ((he.const_mul 2).add (slack_zero.mono_left hl))
  have hn : ∀ᶠ n : ℕ in l, envelope r A ^ 42 ≤ (n:ℝ) :=
    (cast_top.mono_left hl).eventually (eventually_ge_atTop _)
  filter_upwards [hw,hn,(eventually_ge_atTop 1).filter_mono hl] with n h' hn' hp
  obtain ⟨d,N,u,v,hv,he',hm⟩ := h'
  intro m hm' hk
  have hx : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hp)
  exact pooled_bound hv _ (removed_le n r ha) hA he' hn'
    (hk.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hx))
    (hm _ hm' (hk.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hx)))

theorem threshold_of_means [l.NeBot] (hd : 3 ≤ r) (hl : l ≤ atTop)
    (ha : 0 ≤ a) (hu : a ≤ 1) (hne : F.characteristic ≠ G.characteristic)
    (hF : ∀ᶠ n in l, admissible F n) (hG : ∀ᶠ n in l, admissible G n)
    (p : MeanControl F hd ha hu l) (q : MeanControl G hd ha hu l) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ → ℕ, Tendsto k l atTop → logRange l k c →
      (tests (experiment F hd ha) (experiment G hd ha) k l ↔
        ∃ z ∈ Profile.changed (F.profile hd ha hu) (G.profile hd ha hu),
          Real.sqrt ((r:ℝ)-1) ≤ a * Real.sqrt ‖z‖) :=
  threshold_of_forward hd hl ha hu hne hF hG (forward_of_means hd hl ha hu p)
    (forward_of_means hd hl ha hu q)

end Virial.RandomMatching.Inverse.Noise
end

/-! At complete deletion the entire conditioned distribution forgets
the base. At full retention the ordinary growing-window theorem applies. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open Bass
variable {n r : ℕ} {l : Filter ℕ} {F G : Base r}

theorem mix_const {X Y : Type} [Fintype X] [Fintype Y] (P : Law X)
    {K : X → Law Y} {Q : Law Y} (h : ∀ x, P.mass x ≠ 0 → K x = Q) : mix P K = Q := by
  apply law_ext
  intro y
  calc
    _ = ∑ x, P.mass x * Q.mass y := by
      refine sum_congr rfl fun x _ => ?_
      by_cases he : P.mass x = 0
      · simp [he]
      rw [h x he]
    _ = _ := by rw [← sum_mul,Lift.total,one_mul]

theorem none_removed (P : Law (Pairing n r)) : before P (show (0:ℝ) ≤ 1 by norm_num) = P := by
  apply mix_const
  intro D hD
  have hx := deletion_size hD
  have he : D = ∅ := card_eq_zero.mp (by simpa [removed] using hx)
  subst D
  apply scatter_stationary
  intro p q h
  have hr := (rematch_support ∅ p q).mp ((scatter_pos _ p q).mpr h)
  rw [show q = p from Equiv.ext (fun x => hr x (notMem_empty _))]

theorem all_removed (P : Law (Pairing n r)) : before P (le_refl (0:ℝ)) =
    uniform univ (show (univ : Finset (Pairing n r)).Nonempty from
      ⟨Equiv.refl _,mem_univ _⟩) := by
  apply mix_const
  intro D hD
  have hx := deletion_size hD
  have he : D = univ := eq_of_subset_of_card_le (subset_univ _) (by
    rw [hx,removed,sub_zero,one_mul,Nat.floor_natCast]; simp [Stub])
  subst D
  apply mix_const
  intro p _
  apply law_ext
  intro q
  have hf : fiber (exposed (univ : EdgeSet n r)) p = univ := by
    ext w; simp [mem_fiber,exposed]
  simp only [rematch,scatter,uniform,hf,mem_univ,if_true]

theorem same_at_zero (F G : Base r) (hd : 3 ≤ r) :
    experiment F hd (le_refl (0:ℝ)) = experiment G hd (le_refl (0:ℝ)) := by
  funext n
  rw [experiment,experiment,all_removed,all_removed]

theorem identical [l.NeBot] (P : (n : ℕ) → Law (Pairing n r)) (k : ℕ → ℕ) :
    ¬tests P P k l := by
  rintro ⟨A,hA⟩
  obtain ⟨n,hn⟩ := (hA.eventually (gt_mem_nhds (zero_lt_one' ℝ))).exists
  apply (not_le.mpr hn)
  rw [← one (P n)]
  apply error_union
  intro x _
  by_cases h : observation x (k n) ∈ A n
  · exact Or.inr h
  · exact Or.inl h

theorem threshold_zero [l.NeBot] (F G : Base r) (hd : 3 ≤ r) (k : ℕ → ℕ) :
    tests (experiment F hd (le_refl (0:ℝ))) (experiment G hd (le_refl (0:ℝ))) k l ↔
      ∃ z ∈ Profile.changed (F.profile hd (le_refl (0:ℝ)) zero_le_one)
          (G.profile hd (le_refl (0:ℝ)) zero_le_one),
        Real.sqrt ((r:ℝ)-1) ≤ 0 * Real.sqrt ‖z‖ := by
  rw [same_at_zero F G hd]
  constructor
  · exact fun ht => (identical _ _ ht).elim
  · rintro ⟨z,_,hz⟩
    have h : (3:ℝ) ≤ r := by exact_mod_cast hd
    rw [zero_mul] at hz
    exact ((Real.sqrt_pos.mpr (show (0:ℝ) < r-1 by linarith)).not_ge hz).elim

theorem target_one (F : Base r) (hd : 3 ≤ r) :
    target F hd zero_le_one le_rfl = model hd F := by
  have he : (target F hd zero_le_one le_rfl).rate = (model hd F).rate := by
    funext i
    by_cases hi : i = 0
    · subst i
      have h : (model hd F).rate 0 = 0 := rfl
      rw [h]
      simp [target,withPairs,pairRate]
    · simp only [target,withPairs,if_neg hi,model]
  generalize target F hd zero_le_one le_rfl = u at he ⊢
  generalize model hd F = v at he ⊢
  cases u; cases v; congr 1

theorem forward_one (hd : 3 ≤ r) (hl : l ≤ atTop)
    (hs : ∀ᶠ n in l, admissible F n) : Forward F hd zero_le_one le_rfl l := by
  obtain ⟨c,hc,ε,hε,hp⟩ := (lift_cover (F := F) (law := canonical F hd) hl hd
    (hs.mono fun _ h => canonical_lift hd h)).cycles
  unfold Forward
  rw [target_one]
  refine ⟨c,hc,ε,hε,?_⟩
  filter_upwards [hp,hs] with n he ha
  intro m _ hm E
  rw [none_removed]
  obtain ⟨N,D,u,v,hu,hsep,_⟩ := (canonical_lift hd ha).certified.data
  have hx : eventMass (canonical F hd n) ((fun p => counts p m) ⁻¹' E) =
      eventMass (canonical F hd n) ((fun p => inventory p m) ⁻¹' E) := by
    rw [eventMass,eventMass,tsum_fintype,tsum_fintype]
    refine sum_congr rfl fun p _ => ?_
    by_cases ht : (canonical F hd n).mass p = 0
    · simp [Set.indicator,ht]
    · simp [Set.indicator,counts_eq (hu.simplePair hsep ht)]
  rw [hx]
  exact (he m hm).2 E

theorem threshold_one [l.NeBot] (hd : 3 ≤ r) (hl : l ≤ atTop)
    (hne : F.characteristic ≠ G.characteristic)
    (hF : ∀ᶠ n in l, admissible F n) (hG : ∀ᶠ n in l, admissible G n) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ → ℕ, Tendsto k l atTop → logRange l k c →
      (tests (experiment F hd zero_le_one) (experiment G hd zero_le_one) k l ↔
        ∃ z ∈ Profile.changed (F.profile hd zero_le_one le_rfl) (G.profile hd zero_le_one le_rfl),
          Real.sqrt ((r:ℝ)-1) ≤ 1 * Real.sqrt ‖z‖) :=
  threshold_of_forward hd hl zero_le_one le_rfl hne hF hG (forward_one hd hl hF)
    (forward_one hd hl hG)

end Virial.RandomMatching.Inverse.Noise
end
