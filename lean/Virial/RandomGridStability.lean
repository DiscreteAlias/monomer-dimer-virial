import Virial.RandomGridExp
import Virial.RandomTail

/-!
Take the logarithm on the grid. A small error in the ordinary exponential
is sufficient, without an a priori bound on the logarithm of the first array.
-/

noncomputable section
open Finset
namespace Virial.RandomMatching

variable {n m : ℕ} {f g A : ℕ → ℝ}

theorem truncMass_congr (h : ∀ i, i ≤ m → f i = g i) : truncMass m f = truncMass m g :=
  sum_congr rfl fun i hi => congrArg _ (h i (mem_range_succ_iff.mp hi))

theorem truncMass_coeff_congr (n : ℕ) (h : ∀ i, i ≤ m → f i = g i) :
    truncMass m (coeff n f) = truncMass m (coeff n g) := by
  refine truncMass_congr fun j hj => ?_
  rw [coeff, coeff, diff_congr (f := f) (g := g) (k := j) (i := 0) (fun i _ hi => h i (by omega))]

theorem truncMass_wt (hm : m ≤ n) (f : ℕ → ℝ) :
    truncMass m (coeff n f) = wt n 1 (truncNewton m f) := by
  rw [wt_truncNewton hm]
  simp [truncMass]

theorem truncMass_le_wt (hm : m ≤ n) (f : ℕ → ℝ) :
    truncMass m (coeff n f) ≤ wt n 1 f := by
  simpa only [truncMass, wt, one_pow, one_mul] using truncMass_mono hm (coeff n f)

theorem truncMass_exp (hm : m ≤ n) (f : ℕ → ℝ) :
    truncMass m (coeff n (fun i => Real.exp (f i))) ≤ Real.exp (truncMass m (coeff n f)) := by
  rw [truncMass_coeff_congr (m := m) (f := fun i => Real.exp (f i))
    (g := fun i => Real.exp (truncNewton m f i)) n
    (fun _ hi => congrArg _ (truncNewton_eval hi f).symm), truncMass_wt hm f]
  exact (truncMass_le_wt hm _).trans (wt_exp_le n le_rfl _)

theorem truncMass_log (hm : m ≤ n) (hf : truncMass m (coeff n f) ≤ 1/2) :
    truncMass m (coeff n (fun i => Real.log (1 + f i))) ≤ 2 * truncMass m (coeff n f) := by
  rw [truncMass_wt hm] at hf
  rw [truncMass_coeff_congr (m := m) (f := fun i => Real.log (1 + f i))
    (g := fun i => Real.log (1 + truncNewton m f i)) n
    (fun i hi => by dsimp only; rw [truncNewton_eval hi]), truncMass_wt hm f]
  exact (truncMass_le_wt hm _).trans (wt_log_linear_le n le_rfl _ hf)

theorem grid_log_stability (hm : m ≤ n) (h g : ℕ → ℝ) {e : ℝ}
    (he : truncMass m (fun j => coeff n (fun i => Real.exp (h i)) j -
        coeff n (fun i => Real.exp (g i)) j) ≤ e)
    (hs : e * Real.exp (truncMass m (coeff n g)) ≤ 1/2) :
    truncMass m (fun j => coeff n h j - coeff n g j) ≤
      2 * (e * Real.exp (truncMass m (coeff n g))) := by
  let F := fun i => Real.exp (h i) - Real.exp (g i)
  let G := fun i => Real.exp (-g i)
  let Z := fun i => F i * G i
  have hF : truncMass m (coeff n F) ≤ e := by
    simpa only [truncMass,F,coeff,diff_sub,mul_sub] using he
  have hneg : truncMass m (coeff n (fun i => -g i)) = truncMass m (coeff n g) := by
    rw [show (fun i => -g i) = fun i => (-1:ℝ) * g i by funext; simp]
    simp only [truncMass, coeff, diff_mul]
    simp only [neg_one_mul, mul_neg, abs_neg]
  have hG : truncMass m (coeff n G) ≤ Real.exp (truncMass m (coeff n g)) := by
    simpa only [G,hneg] using truncMass_exp hm (fun i => -g i)
  have hZ : truncMass m (coeff n Z) ≤ e * Real.exp (truncMass m (coeff n g)) :=
    (grid_mul_contraction hm F G).trans
      (mul_le_mul hF hG (truncMass_nonneg _ _) ((truncMass_nonneg _ _).trans hF))
  have hlog : (fun i => Real.log (1 + Z i)) = fun i => h i - g i := by
    funext i
    dsimp only [Z,F,G]
    rw [sub_mul, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      ← add_sub_assoc, add_comm 1, add_sub_cancel_right, Real.log_exp, sub_eq_add_neg]
  have hl := truncMass_log hm (hZ.trans hs)
  rw [hlog] at hl
  refine le_trans (le_of_eq ?_) (hl.trans (mul_le_mul_of_nonneg_left hZ (by norm_num)))
  simp only [truncMass, coeff, diff_sub, mul_sub]

def gridLift (n m : ℕ) (A : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ a ∈ range (m+1), A a * B n a i

theorem gridLift_coeff (hm : m ≤ n) (A : ℕ → ℝ) {j : ℕ} (hj : j ≤ m) :
    coeff n (gridLift n m A) j = A j := by
  unfold gridLift
  rw [coeff, grid_diff_sum (m+1) j 0 (fun a i => A a * B n a i), mul_sum]
  calc
    _ = ∑ a ∈ range (m+1), A a * (if a = j then 1 else 0) := by
      refine sum_congr rfl fun a ha => ?_
      rw [diff_mul, ← grid_basis_coeff ((mem_range_succ_iff.mp ha).trans hm), coeff]
      ring
    _ = _ := by simp [mem_range_succ_iff.mpr hj]

theorem seriesExp_congr (h : ∀ j, j ≤ m → f j = g j) {j : ℕ} (hj : j ≤ m) :
    seriesExp f j = seriesExp g j := by
  have he (l k : ℕ) (hk : k ≤ m) : seriesPow f l k = seriesPow g l k := by
    induction l generalizing k with
    | zero => simp [seriesPow]
    | succ l ih =>
      rw [seriesPow_succ, seriesPow_succ, truncConv, truncConv]
      refine sum_congr rfl fun a ha => ?_
      rw [ih a ((mem_range_succ_iff.mp ha).trans hk), h _ (by omega)]
  exact sum_congr rfl fun l _ => by rw [he l j hj]

/-- A deterministic transport bound from ordinary series to logarithmic Newton
coefficients for any prefix. The reference log vector has zero constant term. -/
theorem grid_log_transport (hn : 0 < n) (hm : m ≤ n) (h : ℕ → ℝ)
    (ha : A 0 = 0) {e : ℝ}
    (he : truncMass m (fun j => coeff n (fun i => Real.exp (h i)) j - seriesExp A j) ≤ e)
    (hs : (e + 2 * (m:ℝ)^2 / n * Real.exp (2 * truncMass m A)) *
      Real.exp (truncMass m A) ≤ 1/2) :
    truncMass m (fun j => coeff n h j - A j) ≤
      2 * ((e + 2 * (m:ℝ)^2 / n * Real.exp (2 * truncMass m A)) *
        Real.exp (truncMass m A)) := by
  let g := gridLift n m A
  have hg (j : ℕ) (hj : j ≤ m) : coeff n g j = A j := gridLift_coeff hm A hj
  have hg₀ : g 0 = 0 := by simpa [coeff,diff] using (hg 0 (Nat.zero_le _)).trans ha
  have hx := truncMass_congr hg
  have hd := grid_exp_defect hn hm g hg₀
  rw [hx] at hd
  have hd' : truncMass m (fun j => seriesExp A j - coeff n (fun i => Real.exp (g i)) j) ≤
      2 * (m:ℝ)^2 / n * Real.exp (2 * truncMass m A) := by
    refine le_trans (le_of_eq ?_) hd
    unfold truncMass
    refine sum_congr rfl fun j hj => ?_
    dsimp only
    rw [seriesExp_congr hg (mem_range_succ_iff.mp hj),abs_sub_comm]
  have hc := (truncMass_triangle m (coeff n (fun i => Real.exp (h i))) (seriesExp A)
    (coeff n (fun i => Real.exp (g i)))).trans (add_le_add he hd')
  have hh := grid_log_stability hm h g hc (by rw [hx]; exact hs)
  rw [hx] at hh
  exact le_trans (le_of_eq (truncMass_congr fun j hj => by rw [hg j hj])) hh

end Virial.RandomMatching
