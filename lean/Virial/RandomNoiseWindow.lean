import Virial.RandomNoiseLocal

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
