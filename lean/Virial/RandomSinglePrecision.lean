import Virial.RandomSinglePerturbation

/-!
# Consistency under bounded relative errors

The precision budget is stated in powers of k/n. For tolerance 2^(-B),
one may take the integer part of B/log₂(n/k). It suffices to check
divergence on common admissible subsequences for different spectra.
-/
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse
open Estimation
variable {n r k j m b : ℕ} {S C z : ℝ} {l : Filter ℕ}

def limited (n r k b : ℕ) := min (depth n r k) (min (k/4) ((b-1)/4))

theorem limited_grows (hr : 3 ≤ r) (hl : l ≤ atTop) {k b : ℕ → ℕ}
    (hg : Tendsto k l atTop) (hk : Tendsto (fun n => (k n:ℝ)/n) l (𝓝 0))
    (hb : Tendsto b l atTop) :
    Tendsto (fun n => limited n r (k n) (b n)) l atTop := by
  refine tendsto_atTop.2 fun i => ?_
  filter_upwards [tendsto_atTop.1 (depth_grows hr hl hg hk) i, tendsto_atTop.1 hg (4*i),
    tendsto_atTop.1 hb (4*i+1)] with n hn h₁ h₂
  unfold limited
  omega

theorem good_report {p : Pairing n r}
    (hr : 3 ≤ r) (hk : k ≤ n) (hn : 0 < n) (hg : 0 < gap n r k)
    (hS : 1 ≤ S) (hs : S*scale n r k ≤ 1)
    (hm : 4*m ≤ k) (hm' : 4*m+1 ≤ b)
    (ht : 16*r*((k:ℝ)/n) ≤ 1) (hu : (k:ℝ)/n < 1/8)
    (hC : Inverse.mass (loopCoeff p) k S * price S n r k m < 1/4)
    (hp : CleanSimple p m) (he : |z - observation p k| ≤ ((k:ℝ)/n)^b * observation p k) :
    Good p k m S z := by
  have hx : 0 ≤ scale n r k := by unfold scale; positivity
  have hpos : 0 < S := by linarith
  have hw : 0 ≤ Inverse.mass (loopCoeff p) k S := by
    unfold Inverse.mass
    exact sum_nonneg fun _ _ => by positivity
  have hf := ordered_falls hr hk hg
  have h₀ := hf.pos 0 (by omega)
  have h₁ := hf.pos (2*m) (by omega)
  have ha : observation p k ≤ 2 * ordered n r k 0 := by
    have hy := observation_tail hr hk hp.1 hg hS hs 0 (by intros; omega)
    rw [zero_add, pow_one] at hy
    have hz := mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (mul_nonneg hpos.le hx) (one_le_pow₀ hS : 1 ≤ S^(2*m))) hw
    unfold price at hC
    exact (div_le_iff₀ h₀).mp (by linarith [(abs_le.mp hy).2])
  have hd := reverse_prefix hr hk hg hn (i := 2*m) (by omega) ht
  have hpow := pow_le_pow_of_le_one (by positivity : 0 ≤ (k:ℝ)/n)
    (show (k:ℝ)/n ≤ 1 by linarith) (show 2*(2*m)+1 ≤ b by omega)
  have ho : 0 ≤ observation p k := Nat.cast_nonneg _
  refine ⟨hp.1, hp.2, he.trans_lt ?_⟩
  refine lt_of_le_of_lt (mul_le_mul hpow ha ho (by positivity)) ?_
  rw [pow_succ]
  calc
    _ = (2 * ((k:ℝ)/n)) * (((k:ℝ)/n)^(2*(2*m)) * ordered n r k 0) := by ring
    _ ≤ (2 * ((k:ℝ)/n)) * ordered n r k (2*m) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ < _ := mul_lt_mul_of_pos_right (by linarith) h₁


theorem price_mono (hS : 1 ≤ S) (hx : 0 ≤ scale n r k) (hj : j ≤ m) :
    price S n r k j ≤ price S n r k m := by
  have hpos : 0 < S := by linarith
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hS (by omega : 2*j ≤ 2*m)) (by positivity)

theorem good_perturbed (hr : 3 ≤ r) (hl : l ≤ atTop) (hS : 1 ≤ S)
    (P : (n : ℕ) → Law (Pairing n r)) (k b : ℕ → ℕ) (z : (n : ℕ) → Pairing n r → ℝ)
    (hg : Tendsto k l atTop) (hk : Tendsto (fun n => (k n:ℝ)/n) l (𝓝 0))
    (hb : Tendsto b l atTop) (ht : TightMass P k S l)
    (hc : Tendsto (fun n => eventMass (P n) {p | ¬ CleanSimple p (limited n r (k n) (b n))})
      l (𝓝 0))
    (hz : ∀ᶠ n in l, ∀ p, |z n p - observation p (k n)| ≤ ((k n:ℝ)/n)^(b n) * observation p (k n)) :
    Tendsto (fun n => eventMass (P n)
      {p | ¬ Good p (k n) (limited n r (k n) (b n)) S (z n p)}) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C,hC,hbound⟩ := ht (ε/2) (by positivity)
  have hsmall := ((depth_price hr hl hg hk hS).const_mul C).eventually
    (gt_mem_nhds (show C * 0 < 1/4 by norm_num))
  have h₁ := ((scale_zero hr hl hk).const_mul S).eventually (gt_mem_nhds (show S * 0 < 1 by simp))
  have h₂ := (hk.const_mul (16*r:ℝ)).eventually (gt_mem_nhds (show (16*r:ℝ) * 0 < 1 by simp))
  have h₃ := hk.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))
  filter_upwards [sublinear_range hr hl hk, (eventually_ge_atTop 1).filter_mono hl,
    tendsto_atTop.1 hb 1, hbound, hsmall, hc.eventually (gt_mem_nhds (half_pos hε)), h₁, h₂,
    h₃, hz] with n hd hn hb' hw hs he hx hu hv hz'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (event_nonneg _ _)]
  refine lt_of_le_of_lt (error_union (P n) ?_) ((add_lt_add he hw).trans_eq (add_halves ε))
  intro p hp
  by_contra h
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not, not_lt] at h
  apply hp
  refine good_report hr hd.1 hn hd.2.1 hS (le_of_lt hx) ?_ ?_ (le_of_lt hu) hv ?_ h.1 (hz' p)
  · unfold limited; omega
  · unfold limited; omega
  · have hnn : 0 ≤ price S n r (k n) (limited n r (k n) (b n)) := by
      have hsc := hd.2.2.1
      have hpos : 0 < S := by linarith
      unfold price
      positivity
    exact (mul_le_mul h.2 (price_mono hS hd.2.2.1 (min_le_left _ _)) hnn hC.le).trans_lt hs


/-- Pointwise consistency for all deterministic reports in the allowable
interval. A reporting rule can even depend on unobserved graph data. -/
theorem recover_perturbed (hr : 3 ≤ r) (hl : l ≤ atTop)
    (H : ℕ → Profile ((r:ℝ)-1) 1) (valid : ℕ → ℕ → Prop) (h : ℕ)
    (P : (n : ℕ) → Law (Pairing n r)) (k b : ℕ → ℕ) (z : (n : ℕ) → Pairing n r → ℝ)
    (hg : Tendsto k l atTop) (hk : Tendsto (fun n => (k n:ℝ)/n) l (𝓝 0))
    (hh : ∀ᶠ n in l, valid n h)
    (hpair : ∀ i, (H i).adj ≠ (H h).adj → ∀ t, ∀ᶠ n in l, valid n i → t ≤ b n)
    (hz : ∀ᶠ n in l, ∀ p, |z n p - observation p (k n)| ≤ ((k n:ℝ)/n)^(b n) * observation p (k n))
    {S : ℝ} (hS : 1 ≤ S) (ht : TightMass P k S l)
    (hc : Tendsto (fun n => eventMass (P n) {p | ¬ CleanSimple p (limited n r (k n) (b n))}) l (𝓝 0))
    (δ : ℕ → ℝ) (hδ : Tendsto δ l (𝓝 0))
    (ha : ∀ᶠ n in l, NearLaw (P n) (fun p => inventory p (limited n r (k n) (b n)))
      (productLaw (H h).means (limited n r (k n) (b n))) (δ n)) :
    Tendsto (fun n => error (fun i => (H i).adj) (fun i => (H i).means)
      (candidateList (valid n) (b n)) h (P n) (k n) (limited n r (k n) (b n)) (z n)) l (𝓝 0) := by
  have hq : 0 < (r:ℝ)-1 := by
    have : (3:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  let m := fun n => limited n r (k n) (b n)
  let law := fun n i => productLaw (H i).means (m n)
  let label := fun i => (H i).adj
  refine precision_consistency label valid b h law hh hpair
    (discrepancy := fun n => δ n + eventMass (P n) {p | ¬ Good p (k n) (m n) S (z n p)})
    (fun _ => event_nonneg _ _) ?_ ?_ ?_ ?_
  · intro n hn
    have he : {p | estimate label (fun i => (H i).means) (candidateList (valid n) (b n))
        n r (k n) (m n) (z n p) ≠ label h} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun p hp => ?_
      exact hp (forced_label label valid b h n (law n)
        (readCount n r (k n) (m n) (z n p)) hn)
    change eventMass (P n) {p | estimate label _ _ n r (k n) (m n) (z n p) ≠ label h} = 0
    rw [he]
    simp [eventMass]
  · have h₁ := ((scale_zero hr hl hk).const_mul S).eventually
      (gt_mem_nhds (show S * 0 < 1 by simp))
    filter_upwards [sublinear_range hr hl hk,h₁,ha] with n hd hx hv
    have hm : 2*m n ≤ k n := by unfold m limited; omega
    exact error_le label (fun i => (H i).means) _ h (P n) (z n) hr hd.1 hm hd.2.1 hS
      (le_of_lt hx) hv
  · intro g hgl hb i hi
    have hm := limited_grows hr (hgl.trans hl) (hg.mono_left hgl) (hk.mono_left hgl) hb
    exact (Profile.noiseless_separation (H := H h) (G := H i) hq (Ne.symm hi)).vanish.comp hm
  · intro g hgl hb
    have ht' : TightMass P k S g := by
      intro ε hε
      obtain ⟨C,hC,hw⟩ := ht ε hε
      exact ⟨C,hC,hw.filter_mono hgl⟩
    have hu := (hδ.mono_left hgl).add (good_perturbed hr (hgl.trans hl) hS P k b z
      (hg.mono_left hgl) (hk.mono_left hgl) hb ht' (hc.mono_left hgl) (hz.filter_mono hgl))
    rw [zero_add] at hu
    exact hu

end Virial.RandomMatching.Inverse
