import Virial.RandomLiftSpectrum
import Virial.RandomSingleDepth
import Virial.RandomSingleConverse

/-!
# Spectral decoding from one observation

A catalogue has no fixed size bound. The filter may be restricted to
multiples of the order of the actual base. Statements about the random
graph law are localized to that one member of the catalogue.
-/
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse
open Estimation

variable {l : Filter ℕ} {r : ℕ}

theorem recover_base (hr : 3 ≤ r) (hl : l ≤ atTop)
    (H : ℕ → Profile ((r:ℝ)-1) 1) (h : ℕ)
    (P : (n : ℕ) → Law (Pairing n r)) (k : ℕ → ℕ)
    (hg : Tendsto k l atTop) (hk : Tendsto (fun n => (k n:ℝ)/n) l (𝓝 0))
    {S : ℝ} (hS : 1 ≤ S) (ht : TightMass P k S l)
    (hc : Tendsto (fun n => eventMass (P n) {p | ¬ CleanSimple p (depth n r (k n))}) l (𝓝 0))
    (δ : ℕ → ℝ) (hδ : Tendsto δ l (𝓝 0))
    (ha : ∀ᶠ n in l, NearLaw (P n) (fun p => inventory p (depth n r (k n)))
      (productLaw (H h).means (depth n r (k n))) (δ n)) :
    Tendsto (fun n => error (fun i => (H i).adj) (fun i => (H i).means)
      (range (n+1)) h (P n) (k n) (depth n r (k n)) (fun p => observation p (k n))) l (𝓝 0) := by
  have hq : 0 < (r:ℝ)-1 := by
    have : (3:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  refine inverse_consistency (fun i => (H i).adj) (fun i => (H i).means)
    (fun n => range (n+1)) h P k (fun n => depth n r (k n)) δ hr hS ?_ ?_
    (depth_grows hr hl hg hk) ?_ (depth_price hr hl hg hk hS) ht hc hδ ha ?_
  · filter_upwards [sublinear_range hr hl hk] with n hn
    exact ⟨hn.1, depth_le _ _ _, hn.2.1⟩
  · have he := ((scale_zero hr hl hk).const_mul S).eventually
      (gt_mem_nhds (show S * 0 < 1 by simp))
    exact he.mono fun _ hu => le_of_lt hu
  · filter_upwards [(eventually_ge_atTop h).filter_mono hl] with n hn
    exact mem_range.mpr (by omega)
  · exact fun i hi => Profile.noiseless_separation (H := H h) (G := H i) hq (Ne.symm hi)


namespace Profile
variable {q a : ℝ} {H G : Profile q a}

/-- Subcritical retention, with cancellations taken into account before
maximizing the modulus. The hypothesis on the labels ensures there is
a nonzero changed root, even for a pair of Ramanujan graphs. -/
theorem summable_of_hidden (hq : 0 < q) (ha : 0 ≤ a) (hd : H.adj ≠ G.adj)
    (hv : ∀ z ∈ changed H G, a * Real.sqrt ‖z‖ < Real.sqrt q) :
    Summable (energy H.means G.means) := by
  obtain ⟨z,hz,he⟩ := distinguishable hq hd
  obtain ⟨w,hw,hmax⟩ := exists_max_image (changed H G) (fun z => ‖z‖) ⟨z,hz⟩
  let R := ‖w‖
  have hr : 0 < R := hq.trans_le (he.trans (hmax z hz))
  let S := (changed H G).image (fun z => z/(R:ℂ))
  let D := fun z : ℂ => (H.mult (z*R) : ℂ) - G.mult (z*R)
  have hc : (R:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine (Spectrum.spectral_threshold (b := a * Real.sqrt R) hq (by positivity) S D
    ?_ ?_ H.means.rate G.means.rate ?_).mpr (hv w hw)
  · intro t ht
    obtain ⟨v,hv',rfl⟩ := mem_image.mp ht
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_le_one hr]
    exact hmax v hv'
  · refine ⟨w/(R:ℂ), mem_image.mpr ⟨w,hw,rfl⟩, ?_, ?_⟩
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      exact div_self hr.ne'
    · unfold D
      rw [div_mul_cancel₀ _ hc, sub_ne_zero]
      exact_mod_cast (mem_changed H G _).mp hw
  · filter_upwards [H.compare, G.compare, normalized_trace (H := H) (G := G) hr]
      with n hn hn' ht
    exact ⟨H.means.nonneg n, G.means.nonneg n, by linarith [hn.1,hn'.1],
      by linarith [hn.2,hn'.2], ht⟩

theorem phase_transition (hq : 0 < q) (ha : 0 ≤ a) (hd : H.adj ≠ G.adj) :
    Tendsto (fun m => affinity (productLaw H.means m) (productLaw G.means m)) atTop (𝓝 0) ↔
      ∃ z ∈ changed H G, Real.sqrt q ≤ a * Real.sqrt ‖z‖ := by
  refine ⟨fun hl => ?_, fun hv => (separated_of_visible hq ha hv).vanish⟩
  by_contra! hn
  simp only [product_affinity] at hl
  have hc := (summable_of_hidden hq ha hd hn).hasSum.tendsto_sum_nat
  exact (Real.exp_pos _).ne' (tendsto_nhds_unique ((hc.neg.div_const (2:ℝ)).rexp) hl)

end Profile
end Virial.RandomMatching.Inverse
