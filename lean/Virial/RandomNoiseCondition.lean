import Virial.RandomNoiseKernel
import Virial.RandomNoiseSymmetry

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
  rw [show A/b/n = (A/n)/b by ring,div_pow,← mul_div_assoc]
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
