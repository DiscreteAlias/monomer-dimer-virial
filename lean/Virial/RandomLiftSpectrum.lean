import Virial.RandomSingleExperiment

/-!
# From squared nonbacktracking roots to the statistical criterion

Index z is the square of a nonbacktracking eigenvalue. The two trivial
Perron roots have already been removed. Multiplicities of all roots at
one z are added, including the double roots at the edge of the tree band.
-/
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse
open Estimation

/-- Vieta's formula guarantees a detectable square for every singular value.
The variable u denotes a squared adjacency eigenvalue. -/
theorem large_square {q : ℝ} (hq : 0 < q) (u : ℝ) :
    ∃ z : ℂ, q ≤ ‖z‖ ∧ (z+q)^2 = (u:ℂ)*z := by
  let b : ℂ := (u:ℂ) - 2*q
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (b^2 - 4*(q:ℂ)^2) (show 0 < 2 by decide)
  let x := (b+w)/2
  let y := (b-w)/2
  have hp : x*y = (q:ℂ)^2 := by
    unfold x y
    linear_combination -hw/4
  have hs : x+y = b := by unfold x y; ring
  have he (z t : ℂ) (ha : z+t = b) (hm : z*t = (q:ℂ)^2) : (z+q)^2 = (u:ℂ)*z := by
    unfold b at ha
    linear_combination z * ha - hm
  by_cases hx : q ≤ ‖x‖
  · exact ⟨x, hx, he x y hs hp⟩
  refine ⟨y, ?_, he y x ((add_comm _ _).trans hs) ((mul_comm _ _).trans hp)⟩
  have h := congrArg norm hp
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq] at h
  by_contra! hy
  nlinarith [mul_le_mul_of_nonneg_left hy.le (norm_nonneg x), norm_nonneg y,
    mul_lt_mul_of_pos_right (lt_of_not_ge hx) hq]

/-- Finite spectral input in Ihara--Bass coordinates. The adjacency label
counts both signs at a squared value u, excluding the trivial ±d. -/
structure Profile (q a : ℝ) where
  roots : Finset ℂ
  mult : ℂ → ℕ
  supported : ∀ z, z ∉ roots → mult z = 0
  adj : ℝ → ℕ
  ihara : ∀ (u : ℝ) (z : ℂ), q ≤ ‖z‖ → (z+q)^2 = (u:ℂ)*z →
    mult z = if z^2 = (q:ℂ)^2 then 2 * adj u else adj u
  means : Means
  trace : ∀ᶠ n in atTop,
    (((means.rate n - Spectrum.baseline q n : ℝ) : ℂ) * (4 * ((n:ℂ)+1))) =
      ((a:ℂ)^2)^(n+1) * ∑ z ∈ roots, (mult z:ℂ) * z^(n+1)
  compare : ∀ᶠ n in atTop,
    Spectrum.baseline q n / 2 ≤ means.rate n ∧ means.rate n ≤ 2 * Spectrum.baseline q n

namespace Profile

variable {q a : ℝ}

def changed (H G : Profile q a) := (H.roots ∪ G.roots).filter fun z => H.mult z ≠ G.mult z

theorem mem_changed (H G : Profile q a) (z : ℂ) :
    z ∈ changed H G ↔ H.mult z ≠ G.mult z := by
  rw [changed, mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  by_contra he
  rw [mem_union, not_or] at he
  exact h ((H.supported z he.1).trans (G.supported z he.2).symm)

theorem distinguishable {H G : Profile q a} (hq : 0 < q) (hd : H.adj ≠ G.adj) :
    ∃ z ∈ changed H G, q ≤ ‖z‖ := by
  obtain ⟨u, hu⟩ := Function.ne_iff.mp hd
  obtain ⟨z,hz,hv⟩ := large_square hq u
  refine ⟨z,(mem_changed H G z).mpr ?_,hz⟩
  rw [H.ihara u z hz hv, G.ihara u z hz hv]
  split <;> omega

theorem trace_diff (H G : Profile q a) :
    ∀ᶠ n in atTop, (((H.means.rate n - G.means.rate n : ℝ) : ℂ) * (4 * ((n:ℂ)+1))) =
      ((a:ℂ)^2)^(n+1) * ∑ z ∈ changed H G, ((H.mult z:ℂ)-G.mult z) * z^(n+1) := by
  filter_upwards [H.trace,G.trace] with n hh hg
  have expand (T : Profile q a) (ht : T.roots ⊆ H.roots ∪ G.roots) :
      (∑ z ∈ T.roots, (T.mult z:ℂ) * z^(n+1)) =
      ∑ z ∈ H.roots ∪ G.roots, (T.mult z:ℂ) * z^(n+1) :=
    sum_subset ht fun z _ hz => by rw [T.supported z hz, Nat.cast_zero, zero_mul]
  have cut : (∑ z ∈ changed H G, ((H.mult z:ℂ)-G.mult z) * z^(n+1)) =
      ∑ z ∈ H.roots ∪ G.roots, ((H.mult z:ℂ)-G.mult z) * z^(n+1) := by
    refine sum_subset (filter_subset _ _) ?_
    intro z _ hz
    rw [mem_changed, not_not] at hz
    rw [hz,sub_self,zero_mul]
  rw [expand H subset_union_left] at hh
  rw [expand G subset_union_right] at hg
  rw [cut]
  simp only [sub_mul, sum_sub_distrib, Complex.ofReal_sub] at hh hg ⊢
  linear_combination hh - hg


theorem normalized_trace {H G : Profile q a} {R : ℝ} (hR : 0 < R) :
    let S := (changed H G).image (fun z => z/(R:ℂ))
    let D := fun z : ℂ => (H.mult (z*R) : ℂ) - G.mult (z*R)
    ∀ᶠ n in atTop, |H.means.rate n - G.means.rate n| =
      ((a * Real.sqrt R)^2)^(n+1) * ‖Spectrum.signal S D n‖ / (4 * ((n:ℝ)+1)) := by
  intro S D
  have hr : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  filter_upwards [trace_diff H G] with n hn
  have hs : (R:ℂ)^(n+1) * Spectrum.signal S D n =
      ∑ z ∈ changed H G, ((H.mult z:ℂ)-G.mult z) * z^(n+1) := by
    unfold Spectrum.signal S
    rw [sum_image (fun x _ y _ h => (div_left_inj' hr).mp h), mul_sum]
    apply sum_congr rfl
    intro z _
    simp only [D, div_mul_cancel₀ _ hr]
    rw [mul_left_comm, ← mul_pow, mul_div_cancel₀ _ hr]
  rw [← hs, ← mul_assoc _ _ (Spectrum.signal S D n), ← mul_pow] at hn
  have hnorm := congrArg norm hn
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul _ (Spectrum.signal S D n), norm_pow, norm_mul _ (R:ℂ), norm_pow,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hR, sq_abs] at hnorm
  have hc : ‖4 * ((n:ℂ)+1)‖ = 4 * ((n:ℝ)+1) := by
    have e : (4 * ((n:ℂ)+1)) = ((4 * ((n:ℝ)+1) : ℝ) : ℂ) := by push_cast <;> rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hc] at hnorm
  rw [eq_div_iff (by positivity : (4:ℝ)*((n:ℝ)+1) ≠ 0), mul_pow a, Real.sq_sqrt hR.le]
  exact hnorm

theorem separated_of_visible {H G : Profile q a} (hq : 0 < q) (ha : 0 ≤ a)
    (hv : ∃ z ∈ changed H G, Real.sqrt q ≤ a * Real.sqrt ‖z‖) :
    Separated H.means G.means := by
  obtain ⟨z,hz,he⟩ := hv
  obtain ⟨w,hw,hmax⟩ := exists_max_image (changed H G) (fun z => ‖z‖) ⟨z,hz⟩
  let R := ‖w‖
  have hlo : Real.sqrt q ≤ a * Real.sqrt R :=
    he.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hmax z hz)) ha)
  have hr : 0 < R := by
    by_contra! h
    rw [Real.sqrt_eq_zero_of_nonpos h, mul_zero] at hlo
    exact (Real.sqrt_pos.mpr hq).not_ge hlo
  let S := (changed H G).image (fun z => z/(R:ℂ))
  let D := fun z : ℂ => (H.mult (z*R) : ℂ) - G.mult (z*R)
  have hc : (R:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨q, a * Real.sqrt R, hq, by positivity, hlo, S, D, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_le_one hr]
    exact hmax v hv
  · refine ⟨w/(R:ℂ), mem_image.mpr ⟨w,hw,rfl⟩, ?_, ?_⟩
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      exact div_self hr.ne'
    · unfold D
      rw [div_mul_cancel₀ _ hc, sub_ne_zero]
      exact_mod_cast (mem_changed H G _).mp hw
  · filter_upwards [H.compare, G.compare, normalized_trace (H := H) (G := G) hr]
      with n hn hn' ht
    exact ⟨by linarith [hn.1,hn'.1], by linarith [hn.2,hn'.2], ht⟩

theorem noiseless_separation {H G : Profile q 1} (hq : 0 < q) (hd : H.adj ≠ G.adj) :
    Separated H.means G.means := by
  obtain ⟨z,hz,hl⟩ := distinguishable hq hd
  apply separated_of_visible hq zero_le_one
  exact ⟨z,hz,by rw [one_mul]; exact Real.sqrt_le_sqrt hl⟩

end Profile
end Virial.RandomMatching.Inverse
