import Virial.SignRadii
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Pringsheim's theorem for the real scalar series used in the sign argument

If the sum extends analytically to its positive radius R, expand both functions
at x just to the left of R. Uniqueness gives the same coefficients and the new
series converges at a positive displacement y with x + y > R. Nonnegativity
allows the shifted series to be regrouped by original degree even at that point.
-/

namespace Virial.Signs

open Filter FormalMultilinearSeries
open scoped ENNReal NNReal Topology

private theorem regroup_nonneg {α : Type*} {β : α → Type*}
    {u : (Σ i, β i) → ℝ} {v : α → ℝ} {s : ℝ} (hu : ∀ i, 0 ≤ u i)
    (hv : HasSum v s) (h : ∀ i, HasSum (fun j => u ⟨i, j⟩) (v i)) :
    HasSum u s := by
  apply HasSum.sigma_of_hasSum hv h
  refine (summable_sigma_of_nonneg hu).mpr ⟨fun i => (h i).summable, ?_⟩
  exact hv.summable.congr fun i => (h i).tsum_eq.symm

/-- For nonnegative coefficients a convergent shift at x can be expanded back
into the original series at x + y whenever both arguments are nonnegative. -/
theorem shifted_radius_bound {c : ℕ → ℝ} {x y : ℝ} (hc : ∀ n, 0 ≤ c n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : ‖x‖ₑ < radiusOf c)
    (hs : ‖y‖ₑ < ((ofScalars ℝ c).changeOrigin x).radius) :
    ‖x + y‖ₑ ≤ radiusOf c := by
  let p := ofScalars ℝ c
  -- The shifted degree k counts arguments equal to y. The remaining l
  -- arguments equal x and are placed in the slots of the subset s.
  let u : (Σ k l : ℕ, {s : Finset (Fin (k + l)) // s.card = l}) → ℝ :=
    fun i => p.changeOriginSeriesTerm i.1 i.2.1 i.2.2 i.2.2.2 (fun _ => x) (fun _ => y)
  have hu : ∀ i, 0 ≤ u i := by
    rintro ⟨k, l, s, hcard⟩
    simp only [u, changeOriginSeriesTerm_apply, p, ofScalars,
      ContinuousMultilinearMap.smul_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
      smul_eq_mul, List.prod_ofFn]
    refine mul_nonneg (hc _) (Finset.prod_nonneg ?_)
    intro i _
    by_cases hi : i ∈ s <;> simp [hi, hx, hy]
  have hsum : HasSum u ((p.changeOrigin x).sum y) := by
    refine regroup_nonneg hu ((p.changeOrigin x).hasSum (mem_eball_zero_iff.mpr hs)) ?_
    intro k
    have hp : 0 < p.radius := (zero_le _).trans_lt hr
    have hrow := (p.hasFPowerSeriesOnBall_changeOrigin k hp).hasSum
      (mem_eball_zero_iff.mpr hr)
    rw [zero_add] at hrow
    refine regroup_nonneg (fun i => hu ⟨k, i⟩)
      (ContinuousMultilinearMap.hasSum_eval hrow (fun _ => y)) ?_
    intro l
    simp only [changeOriginSeries, ContinuousMultilinearMap.sum_apply]
    exact hasSum_fintype _
  -- Reindex (k,l,s) by (k+l,s), then use multilinearity in each finite row.
  have horig : HasSum (fun n => p n (fun _ => x + y)) ((p.changeOrigin x).sum y) := by
    refine HasSum.sigma (changeOriginIndexEquiv.symm.hasSum_iff.mpr hsum) ?_
    intro n
    rw [← Pi.add_def, (p n).map_add_univ (fun _ => x) (fun _ => y)]
    simp_rw [← changeOriginSeriesTerm_changeOriginIndexEquiv_symm]
    exact hasSum_fintype _
  apply p.le_radius_of_summable_norm (r := ‖x + y‖₊)
  refine horig.summable.congr ?_
  intro n
  change ofScalars ℝ c n (fun _ => x + y) = ‖ofScalars ℝ c n‖ * ‖x + y‖ ^ n
  rw [ofScalars_apply_eq, smul_eq_mul, ofScalars_norm, Real.norm_of_nonneg (hc n),
    Real.norm_of_nonneg (add_nonneg hx hy)]

/-- A scalar series of nonnegative real coefficients and finite positive radius R
cannot agree on (0,R) with a function real analytic at R. -/
theorem pringsheim {R : ℝ} (hR : 0 < R) : PringsheimAt R := by
  intro c hc hr hcont
  obtain ⟨f, ⟨q, r, hq⟩, hsum⟩ := hcont
  let p := ofScalars ℝ c
  obtain ⟨δ, hδ0, hδr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hq.r_pos
  have hδ : 0 < (δ : ℝ) := ENNReal.coe_pos.mp hδ0
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hR (show 0 < (δ : ℝ) / 3 by linarith))
  obtain ⟨htR, htδ⟩ := lt_min_iff.mp ht'
  let x := R - t
  let y := 2 * t
  have hx : 0 < x := sub_pos.mpr htR
  have hxR : x < R := sub_lt_self R ht
  have hy : 0 < y := mul_pos zero_lt_two ht
  have hxy : R < x + y := by dsimp only [x, y]; linarith
  have hxrad : ‖x‖ₑ < p.radius := by
    change ‖x‖ₑ < radiusOf c
    rw [hr, Real.enorm_of_nonneg hx.le, ENNReal.ofReal_lt_ofReal_iff hR]
    exact hxR
  have hball : (‖y‖₊ : ℝ≥0∞) + ‖x - R‖₊ < r := by
    apply lt_trans _ hδr
    rw [← ENNReal.coe_add, ENNReal.coe_lt_coe]
    change ‖y‖ + ‖x - R‖ < (δ : ℝ)
    rw [Real.norm_of_nonneg hy.le, Real.norm_of_nonpos (sub_nonpos.mpr hxR.le)]
    dsimp only [x, y]
    linarith
  have hxq : (‖x - R‖₊ : ℝ≥0∞) < r := (le_add_left le_rfl).trans_lt hball
  have hq' := hq.changeOrigin (y := x - R) hxq
  rw [add_sub_cancel] at hq'
  have hp' := (p.hasFPowerSeriesOnBall ((zero_le _).trans_lt hxrad)).changeOrigin
    (y := x) hxrad
  rw [zero_add] at hp'
  have heq : p.changeOrigin x = q.changeOrigin (x - R) := by
    apply hp'.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hq'.hasFPowerSeriesAt
    filter_upwards [Ioo_mem_nhds hx hxR] with z hz
    change (∑' n, ofScalars ℝ c n (fun _ => z)) = f z
    simpa only [ofScalars_apply_eq, smul_eq_mul] using (hsum z hz.1 hz.2).tsum_eq
  have hyrad : ‖y‖ₑ < (p.changeOrigin x).radius := by
    rw [heq]
    exact (lt_tsub_iff_right.mpr hball).trans_le hq'.r_le
  have hle := shifted_radius_bound hc hx.le hy.le hxrad hyrad
  rw [hr, Real.enorm_of_nonneg (add_pos hx hy).le] at hle
  exact (not_lt_of_ge hle) ((ENNReal.ofReal_lt_ofReal_iff (add_pos hx hy)).mpr hxy)

/-- The analytic sign conclusion for any sequence with the stated radius,
continuation and entropy normalization. -/
theorem four_rates {m a : ℕ → ℝ} {R : ℝ} (hR : 0 < R) (hR1 : R < 1)
    (hr : radiusOf m = ENNReal.ofReal R) (hm : Continues m R)
    (h : CoefficientIdentity m a) :
    HasRate m (1 / R) ∧ HasRate (-m) (1 / R) ∧ HasRate a (1 / R) ∧ HasRate (-a) (1 / R) :=
  four_rates_of_pringsheim hR hR1 hr hm (pringsheim hR) h

/-- Page 10, including a strictly increasing sequence of witnesses for each
signed series and each exponential base strictly between one and 1/R. -/
theorem sign_conclusion {m a : ℕ → ℝ} {R : ℝ} (hR : 0 < R) (hR1 : R < 1)
    (hr : radiusOf m = ENNReal.ofReal R) (hm : Continues m R)
    (h : CoefficientIdentity m a) (c : ℕ → ℝ)
    (hc : c = m ∨ c = -m ∨ c = a ∨ c = -a) :
    limsup (fun k : ℕ => (max 0 (c k)) ^ (1 / (k : ℝ))) atTop = 1 / R ∧
    ∀ q : ℝ, 1 < q → q < 1 / R →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, q ^ φ n < c (φ n) := by
  obtain ⟨hm₁, hm₂, ha₁, ha₂⟩ := four_rates hR hR1 hr hm h
  have hrate : HasRate c (1 / R) := by
    rcases hc with rfl | rfl | rfl | rfl
    · exact hm₁
    · exact hm₂
    · exact ha₁
    · exact ha₂
  exact ⟨hrate.limsup_eq, fun q hq hqR => (hrate.lower q hq hqR).subsequence⟩

end Virial.Signs
