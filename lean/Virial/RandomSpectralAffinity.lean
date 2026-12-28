import Virial.RandomSpectralThreshold
import Virial.RandomSpectralPrecision
import Virial.RandomPoissonInventory

/-!
# Independent Poisson coordinates in the inverse experiment

All parameters, including zero coordinates, are allowed to vary with the
hypothesis. Index i represents cycle length 2(i+1).
-/
noncomputable section
open Finset Filter Topology

namespace Virial.RandomMatching.Inverse.Estimation
open Stein.Smoothing Inventory

structure Means where
  rate : ℕ → ℝ
  nonneg : ∀ i, 0 ≤ rate i

def productLaw (a : Means) (m : ℕ) : Law (Fin m → ℕ) where
  mass := productMass (fun i => a.rate i.val)
  nonneg := productMass_nonneg (fun i => a.nonneg i.val)
  total := productMass_total _ (fun i => a.nonneg i.val)

def energy (a b : Means) (i : ℕ) :=
  (Real.sqrt (a.rate i) - Real.sqrt (b.rate i))^2

def geometricMean (a b : Means) : Means where
  rate i := Real.sqrt (a.rate i) * Real.sqrt (b.rate i)
  nonneg i := by positivity

theorem root_mass {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (i : ℕ) :
    Real.sqrt (Stein.Smoothing.mass a i) * Real.sqrt (Stein.Smoothing.mass b i) =
    Real.exp (-((Real.sqrt a - Real.sqrt b)^2)/2) *
      Stein.Smoothing.mass (Real.sqrt a * Real.sqrt b) i := by
  rw [← Real.sqrt_mul (mass_nonneg ha i), Real.sqrt_eq_iff_eq_sq
    (mul_nonneg (mass_nonneg ha i) (mass_nonneg hb i))
    (mul_nonneg (Real.exp_pos _).le (mass_nonneg (by positivity) i))]
  have hh : Real.exp (-a) * Real.exp (-b) =
      (Real.exp (-((Real.sqrt a - Real.sqrt b)^2)/2) *
        Real.exp (-(Real.sqrt a * Real.sqrt b))) ^ 2 := by
    rw [← Real.exp_add, ← Real.exp_add, sq (Real.exp _), ← Real.exp_add]
    congr 1
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hsq : ((Real.sqrt a * Real.sqrt b)^i)^2 = a^i * b^i := by
    rw [← pow_mul, mul_comm i, pow_mul, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_pow]
  unfold Stein.Smoothing.mass
  rw [← mul_assoc (Real.exp (-((Real.sqrt a - Real.sqrt b)^2)/2)), mul_pow, div_pow, hsq, ← hh]
  ring

theorem product_affinity (a b : Means) (m : ℕ) :
    affinity (productLaw a m) (productLaw b m) =
    Real.exp (-(∑ i ∈ range m, energy a b i)/2) := by
  have h (v : Fin m → ℕ) :
      jointRoot (productLaw a m) (productLaw b m) v =
      Real.exp (-(∑ i ∈ range m, energy a b i)/2) *
        (productLaw (geometricMean a b) m).mass v := by
    simp only [jointRoot, productLaw, productMass]
    rw [Real.sqrt_prod _ (fun i _ => mass_nonneg (a.nonneg i.val) _),
      Real.sqrt_prod _ (fun i _ => mass_nonneg (b.nonneg i.val) _), ← prod_mul_distrib]
    simp only [root_mass (a.nonneg _) (b.nonneg _), prod_mul_distrib,
      ← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib]
    rw [← Fin.sum_univ_eq_sum_range (fun i => -energy a b i) m] <;> rfl
  have t := ((productLaw (geometricMean a b) m).total.mul_left
    (Real.exp (-(∑ i ∈ range m, energy a b i)/2))).tsum_eq
  simp only [affinity, h]
  simpa only [mul_one] using t


theorem spectral_separation {q b : ℝ} (hq : 0 < q) (hb : 0 ≤ b)
    (s : Finset ℂ) (D : ℂ → ℂ) (hs : ∀ z ∈ s, ‖z‖ ≤ 1)
    (h : ∃ z ∈ s, ‖z‖ = 1 ∧ D z ≠ 0) (μ ν : Means)
    (hm : ∀ᶠ n in atTop,
      Spectrum.baseline q n ≤ μ.rate n + ν.rate n ∧
      μ.rate n + ν.rate n ≤ 4 * Spectrum.baseline q n ∧
      |μ.rate n - ν.rate n| = (b^2)^(n+1) * ‖Spectrum.signal s D n‖ / (4 * ((n : ℝ) + 1))) :
    Tendsto (fun m => affinity (productLaw μ m) (productLaw ν m)) atTop (𝓝 0) ↔
      Real.sqrt q ≤ b := by
  have he : Summable (energy μ ν) ↔ b < Real.sqrt q :=
    Spectrum.spectral_threshold hq hb s D hs h μ.rate ν.rate
      (hm.mono (fun n hn => ⟨μ.nonneg n, ν.nonneg n, hn⟩))
  simp only [product_affinity]
  constructor
  · intro ht
    by_contra! hlt
    have hl := (he.mpr hlt).hasSum.tendsto_sum_nat
    have hc := (hl.neg.div_const (2:ℝ)).rexp
    exact (Real.exp_pos _).ne' (tendsto_nhds_unique hc ht)
  · intro hge
    have hl := (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (f := energy μ ν) (fun j => sq_nonneg _)).mp
        (fun hn => not_lt.mpr hge (he.mp hn))
    apply Real.tendsto_exp_atBot.comp
    refine tendsto_atBot.2 fun c => ?_
    filter_upwards [tendsto_atTop.1 hl (-2*c)] with m hm'
    change -(∑ i ∈ range m, energy μ ν i) / 2 ≤ c
    linarith

/-- For an arbitrary decision region E of the first law, both errors cannot
be small when the affinity is bounded away from zero. -/
theorem affinity_obstruction {X : Type*} (p q : Law X) (E : Set X) :
    affinity p q ^ 2 / 2 ≤ eventMass p Eᶜ + eventMass q E := by
  classical
  let t := affinity p q / 2
  have ht : ∀ x, 2 * t * jointRoot p q x ≤
      t^2 * (p.mass x + q.mass x) + ((Eᶜ).indicator p.mass x + E.indicator q.mass x) := by
    intro x
    have hx := Real.sq_sqrt (p.nonneg x)
    have hy := Real.sq_sqrt (q.nonneg x)
    unfold jointRoot
    by_cases h : x ∈ E
    · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (show x ∉ Eᶜ from fun hh => hh h)]
      nlinarith only [sq_nonneg (t * Real.sqrt (p.mass x) - Real.sqrt (q.mass x)),
        congrArg (fun z => t^2 * z) hx, hy, mul_nonneg (sq_nonneg t) (q.nonneg x)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_mem (show x ∈ Eᶜ from h)]
      nlinarith only [sq_nonneg (t * Real.sqrt (q.mass x) - Real.sqrt (p.mass x)),
        congrArg (fun z => t^2 * z) hy, hx, mul_nonneg (sq_nonneg t) (p.nonneg x)]
  have H := hasSum_le ht ((affinity_hasSum p q).mul_left (2*t))
    (((p.total.add q.total).mul_left (t^2)).add
      ((eventMass_hasSum p Eᶜ).add (eventMass_hasSum q E)))
  unfold t at H
  linarith

theorem subcritical_test_bound (μ ν : Means) (hs : Summable (energy μ ν)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ m : ℕ, ∀ E : Set (Fin m → ℕ),
      ε ≤ eventMass (productLaw μ m) Eᶜ + eventMass (productLaw ν m) E := by
  let a := Real.exp (-(∑' j, energy μ ν j)/2)
  have ha : 0 < a := Real.exp_pos _
  refine ⟨a^2/2, by positivity, fun m E => ?_⟩
  refine le_trans ?_ (affinity_obstruction _ _ E)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply pow_le_pow_left₀ ha.le _ 2
  rw [product_affinity]
  apply Real.exp_le_exp.mpr
  have h : (∑ j ∈ range m, energy μ ν j) ≤ ∑' j, energy μ ν j :=
    hs.sum_le_tsum (range m) (fun j _ => sq_nonneg _)
  linarith

end Virial.RandomMatching.Inverse.Estimation
