import Virial.RandomScalarStein
import Virial.RandomPoissonInventory

/-!
# Coordinate replacement for the product Poisson law

Each step replaces one coordinate by a fresh Poisson input. The estimate
at the next step applies to an averaged test, still bounded by one.
-/

noncomputable section
open Finset

namespace Virial.RandomMatching.Stein.Scalar
open Smoothing Inventory

variable {Ω : Type*} [Fintype Ω] {k : ℕ}

/-- The cost of redrawing one coordinate, uniformly over bounded tests. -/
def Redraw (w : Ω → ℝ) (W : Ω → Counts (Fin k)) (i : Fin k) (a D : ℝ) : Prop :=
  ∀ g : Counts (Fin k) → ℝ, (∀ v, |g v| ≤ 1) →
    |(∑ x, w x * g (W x)) -
      ∑ x, w x * avg (mass a) (fun j => g (putAt (W x) i j))| ≤ D

private def rest (v : Counts (Fin (k+1))) : Counts (Fin k) := fun i => v i.succ

private theorem put_head (v : Counts (Fin (k+1))) (j : ℕ) :
    putAt v 0 j = Fin.cons (α := fun _ => ℕ) j (rest v) := by
  funext i
  cases i using Fin.cases <;> simp [putAt, rest]

private theorem put_rest (v : Counts (Fin (k+1))) (i : Fin k) (j : ℕ) :
    rest (putAt v i.succ j) = putAt (rest v) i j := by
  funext b
  simp [rest, putAt]

private def integrateHead (a : ℝ) (g : Counts (Fin (k+1)) → ℝ) (v : Counts (Fin k)) : ℝ :=
  avg (mass a) (fun j => g (Fin.cons (α := fun _ => ℕ) j v))

private theorem product_step (a : Fin (k+1) → ℝ) (ha : ∀ i, 0 ≤ a i)
    (g : Counts (Fin (k+1)) → ℝ) (hg : ∀ v, |g v| ≤ 1) :
    (∑' v, productMass a v * g v) =
      ∑' y, productMass (fun i : Fin k => a i.succ) y * integrateHead (a 0) g y := by
  let e : (Counts (Fin k) × ℕ) ≃ Counts (Fin (k+1)) :=
    (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ => ℕ))
  let f (v : Counts (Fin (k+1))) := productMass a v * g v
  have hs : Summable f := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (productMass_total a ha).summable
    intro v
    unfold f
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (productMass_nonneg ha _)]
    exact mul_le_of_le_one_right (productMass_nonneg ha _) (hg v)
  have ht : HasSum (f ∘ e) (∑' v, f v) := e.hasSum_iff.mpr hs.hasSum
  change (∑' v, f v) = _
  rw [← ht.tsum_eq, ht.summable.tsum_prod]
  refine tsum_congr fun y => ?_
  unfold integrateHead avg
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  change productMass a (Fin.cons (α := fun _ => ℕ) j y) *
    g (Fin.cons (α := fun _ => ℕ) j y) = _
  unfold productMass
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

/-- Uniform coordinate replacement estimates sum to an estimate against
the independent product law. The original coordinates can be dependent. -/
theorem telescope (w : Ω → ℝ) (hw : ∑ x, w x = 1) (k : ℕ) :
    ∀ (W : Ω → Counts (Fin k)) (a D : Fin k → ℝ), (∀ i, 0 ≤ a i) →
      (∀ i, Redraw w W i (a i) (D i)) →
      ∀ g : Counts (Fin k) → ℝ, (∀ v, |g v| ≤ 1) →
        |(∑ x, w x * g (W x)) - ∑' v, productMass a v * g v| ≤ ∑ i, D i := by
  induction k with
  | zero =>
    intro W a D ha _ g _
    let v : Counts (Fin 0) := fun i => Fin.elim0 i
    have he : g = fun _ => g v := funext fun _ => congrArg g (Subsingleton.elim _ _)
    rw [he, ← sum_mul, hw, tsum_mul_right, (productMass_total a ha).tsum_eq, sub_self, abs_zero]
    simp
  | succ k ih =>
    intro W a D ha hc g hg
    let U (x : Ω) := rest (W x)
    let b (i : Fin k) := a i.succ
    let E (i : Fin k) := D i.succ
    have htail (i : Fin k) : Redraw w U i (b i) (E i) := by
      intro G hG
      have h := hc i.succ (fun v => G (rest v)) (fun _ => hG _)
      simpa only [put_rest] using h
    have hg' (v : Counts (Fin k)) : |integrateHead (a 0) g v| ≤ 1 :=
      avg_bound (mass_nonneg (ha 0)) (mass_total _) (fun _ => hg _)
    have hhead := hc 0 g hg
    simp_rw [put_head] at hhead
    have hlast := ih U b E (fun i => ha i.succ) htail (integrateHead (a 0) g) hg'
    rw [product_step a ha g hg, Fin.sum_univ_succ]
    exact (abs_sub_le _ (∑ x, w x * integrateHead (a 0) g (U x)) _).trans
      (add_le_add hhead hlast)

end Virial.RandomMatching.Stein.Scalar
