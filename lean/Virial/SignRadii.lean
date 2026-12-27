import Virial.Signs
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.ChangeOrigin

/-!
# The two sign parts of the virial series (audit, p. 10)

We use the radius of the scalar series in mathlib. Continuation means agreement
on the interval to the left of the radius with a function analytic at the radius.
The sign split is stated separately from the Pringsheim principle it uses.
-/

namespace Virial.Signs

open Filter FormalMultilinearSeries
open scoped ENNReal NNReal

noncomputable section

def radiusOf (c : ℕ → ℝ) : ℝ≥0∞ := (ofScalars ℝ c).radius

def positivePart (c : ℕ → ℝ) : ℕ → ℝ := fun n => max 0 (c n)

def Continues (c : ℕ → ℝ) (R : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, AnalyticAt ℝ f R ∧
    ∀ x : ℝ, 0 < x → x < R → HasSum (fun n : ℕ => c n * x ^ n) (f x)

/-- The required form of Pringsheim's theorem, at a fixed positive real point. -/
def PringsheimAt (R : ℝ) : Prop :=
  ∀ c : ℕ → ℝ, (∀ n, 0 ≤ c n) → radiusOf c = ENNReal.ofReal R → ¬ Continues c R

variable {m a c d : ℕ → ℝ} {R q : ℝ}

theorem Continues.add (hc : Continues c R) (hd : Continues d R) :
    Continues (c + d) R := by
  obtain ⟨f, hf, hs⟩ := hc
  obtain ⟨g, hg, ht⟩ := hd
  refine ⟨f + g, hf.add hg, fun x hx hxR => ?_⟩
  simpa only [Pi.add_apply, add_mul] using (hs x hx hxR).add (ht x hx hxR)

theorem Continues.sub (hc : Continues c R) (hd : Continues d R) :
    Continues (c - d) R := by
  obtain ⟨f, hf, hs⟩ := hc
  obtain ⟨g, hg, ht⟩ := hd
  refine ⟨f - g, hf.sub hg, fun x hx hxR => ?_⟩
  simpa only [Pi.sub_apply, sub_mul] using (hs x hx hxR).sub (ht x hx hxR)

theorem continues_of_lt_radius (hR : 0 < R) (hl : ENNReal.ofReal R < radiusOf c) :
    Continues c R := by
  have hmem (x : ℝ) (hx : 0 < x) (hxR : x ≤ R) :
      x ∈ Metric.eball (0 : ℝ) (ofScalars ℝ c).radius := by
    apply mem_eball_zero_iff.mpr
    change ‖x‖ₑ < radiusOf c
    rw [Real.enorm_of_nonneg hx.le]
    exact (ENNReal.ofReal_le_ofReal hxR).trans_lt hl
  refine ⟨(ofScalars ℝ c).sum, (ofScalars ℝ c).analyticOnNhd R (hmem R hR le_rfl), ?_⟩
  intro x hx hxR
  simpa only [ofScalars_apply_eq, smul_eq_mul] using
    (ofScalars ℝ c).hasSum (hmem x hx hxR.le)

private theorem part_nonneg (c : ℕ → ℝ) (k : ℕ) : 0 ≤ positivePart c k :=
  le_max_left _ _

private theorem radius_le_of_abs (h : ∀ n, |d n| ≤ |c n|) : radiusOf c ≤ radiusOf d := by
  apply FormalMultilinearSeries.radius_le_of_le
  intro k
  simpa only [ofScalars_norm, Real.norm_eq_abs] using h k

/-- If one part had a larger radius, subtraction would continue the other
through its positive real boundary point. -/
theorem sign_radii (hR : 0 < R) (hr : radiusOf m = ENNReal.ofReal R)
    (hm : Continues m R) (hp : PringsheimAt R) :
    radiusOf (positivePart m) = ENNReal.ofReal R ∧
    radiusOf (positivePart (-m)) = ENNReal.ofReal R := by
  let u := positivePart m
  let v := positivePart (-m)
  have huv : m = u - v := by
    funext n
    change m n = max 0 (m n) - max 0 (-m n)
    rcases le_total 0 (m n) with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hu : ENNReal.ofReal R ≤ radiusOf u := by
    rw [← hr]
    apply radius_le_of_abs
    intro n
    rw [abs_of_nonneg (part_nonneg m n)]
    exact max_le (abs_nonneg _) (le_abs_self _)
  have hv : ENNReal.ofReal R ≤ radiusOf v := by
    rw [← hr]
    apply radius_le_of_abs
    intro n
    rw [abs_of_nonneg (part_nonneg (-m) n)]
    exact max_le (abs_nonneg _) (neg_le_abs _)
  have hmin : min (radiusOf u) (radiusOf v) ≤ ENNReal.ofReal R := by
    have h := (ofScalars ℝ u).min_radius_le_radius_add (-(ofScalars ℝ v))
    rw [FormalMultilinearSeries.radius_neg, ← sub_eq_add_neg, ← ofScalars_sub] at h
    rw [← hr, huv]
    exact h
  have hadd : m + v = u := eq_sub_iff_add_eq.mp huv
  have hsub : u - m = v := sub_eq_iff_eq_add.mpr (hadd.symm.trans (add_comm _ _))
  refine ⟨le_antisymm (le_of_not_gt fun h => ?_) hu, le_antisymm (le_of_not_gt fun h => ?_) hv⟩
  · have heq := le_antisymm (le_of_not_gt fun hv' => (not_lt_of_ge hmin) (lt_min h hv')) hv
    have he := (continues_of_lt_radius hR h).sub hm
    rw [hsub] at he
    exact hp v (part_nonneg _) heq he
  · have heq := le_antisymm (le_of_not_gt fun hu' => (not_lt_of_ge hmin) (lt_min hu' h)) hu
    have he := hm.add (continues_of_lt_radius hR h)
    rw [hadd] at he
    exact hp u (part_nonneg _) heq he

private theorem norm_test (c : ℕ → ℝ) (hq : 0 < q) (k : ℕ) :
    ‖ofScalars ℝ (positivePart c) k‖ * (‖q⁻¹‖₊ : ℝ) ^ k ≤ 1 ↔ c k ≤ q ^ k := by
  change ‖ofScalars ℝ (positivePart c) k‖ * ‖q⁻¹‖ ^ k ≤ 1 ↔ _
  rw [ofScalars_norm, Real.norm_of_nonneg (part_nonneg c k),
    Real.norm_of_nonneg (inv_pos.mpr hq).le, inv_pow, ← div_eq_mul_inv,
    div_le_iff₀ (pow_pos hq k), one_mul]
  exact ⟨fun h => (le_max_right _ _).trans h, fun h => max_le (pow_nonneg hq.le k) h⟩

/-- The upper test follows from convergence inside the disk. Failure of the
lower test would bound the terms even at a point beyond the radius. -/
theorem hasRate_of_radius (hR : 0 < R) (hR1 : R < 1)
    (hr : radiusOf (positivePart c) = ENNReal.ofReal R) : HasRate c (1 / R) := by
  have h1 : 1 < 1 / R := by rwa [lt_div_iff₀ hR, one_mul]
  refine ⟨h1, ?_, ?_⟩
  · intro q hq hqR
    have hq0 := zero_lt_one.trans hq
    have ht : radiusOf (positivePart c) < (‖q⁻¹‖₊ : ℝ≥0∞) := by
      change radiusOf (positivePart c) < ‖q⁻¹‖ₑ
      rw [hr, Real.enorm_of_nonneg (inv_pos.mpr hq0).le,
        ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hq0), ← one_div, lt_div_iff₀ hq0, mul_comm]
      exact (lt_div_iff₀ hR).mp hqR
    unfold Exceeds
    intro h
    apply (not_le_of_gt ht)
    apply (ofScalars ℝ (positivePart c)).le_radius_of_eventually_le 1
    exact h.mono (fun k hk => (norm_test c hq0 k).mpr (le_of_not_gt hk))
  · intro q hq
    have hq0 := (zero_lt_one.trans h1).trans hq
    have ht : (‖q⁻¹‖₊ : ℝ≥0∞) < (ofScalars ℝ (positivePart c)).radius := by
      change ‖q⁻¹‖ₑ < radiusOf (positivePart c)
      rw [hr, Real.enorm_of_nonneg (inv_pos.mpr hq0).le, ENNReal.ofReal_lt_ofReal_iff hR,
        ← one_div, div_lt_iff₀ hq0, mul_comm]
      exact (div_lt_iff₀ hR).mp hq
    have hs := (ofScalars ℝ (positivePart c)).summable_norm_mul_pow ht
    filter_upwards [hs.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)] with k hk
    exact (norm_test c hq0 k).mp (le_of_lt hk)

/-- The four rates in the audit, under explicit analytic and normalization inputs.
Apply `HasRate.limsup_eq` or `Exceeds.subsequence` to the desired part. -/
theorem four_rates_of_pringsheim (hR : 0 < R) (hR1 : R < 1)
    (hr : radiusOf m = ENNReal.ofReal R) (hm : Continues m R)
    (hp : PringsheimAt R) (h : CoefficientIdentity m a) :
    HasRate m (1 / R) ∧ HasRate (-m) (1 / R) ∧ HasRate a (1 / R) ∧ HasRate (-a) (1 / R) := by
  obtain ⟨hu, hv⟩ := sign_radii hR hr hm hp
  have hpos := hasRate_of_radius hR hR1 hu
  have hneg := hasRate_of_radius hR hR1 hv
  exact ⟨hpos, hneg, transfer_rates h hpos hneg⟩

end

end Virial.Signs
