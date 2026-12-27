import Virial.CertifiedReturns
import Virial.GraphReturns

/-! Substitute the table estimates directly into the graph-level
residual estimates. No walk-count or kernel hypotheses remain. -/
noncomputable section
namespace Virial.Certificate
open Crystal FirstReturn Spectral MeasureTheory

variable {M : Model} {μ : Measure ℝ} {o s u v : ℝ}

open scoped Classical in
theorem four_density {q : Color 3 → EuclideanSpace ℝ (Fin 4)} {r : Site q}
    {A : TreeSpace (Site q) →L[ℂ] TreeSpace (Site q)}
    (hq : Gram q) (law : RootLaw (graph q) r 3 A μ) (ref : Reference M 3)
    (hz : 0 < M.z.im) (hr : M.ratio 3 < 1) (split : M.split = true)
    (ho : mass (M.turns 3).1 ≤ o) (hs : mass (M.turns 3).2 ≤ s)
    (hu : phase (M.turns 3).1 ≤ u) (hv : phase (M.turns 3).2 ≤ v)
    (hsub : 5 * max o s < 1) (hphase : 5 * max u v < 1) :
    ‖g A M.z - (1 - M.z*M.G)‖ ≤ ‖M.z‖ * ‖M.G‖^2 *
      ((M.allMax mass + (M.prefactor 3 - 1)*M.ordinary mass)*fourBound o s +
        M.prefactor 3*M.allMax phase*fourBound u v) := by
  have hw := four_words hq (mass_row M 3).gauge ho hs hsub
  have hp := four_words hq (phase_row M 3).gauge hu hv hphase
  exact FirstReturn.sharp law ref hz hr (sharp_max split) (all_nn _ _) (ordinary_nn _ _)
    (all_nn _ _) (hw.nonneg r) (hp.nonneg r) hw hp

private def portEq (Y : Type*) [DecidableEq Y] (m : ℕ) :
    DecidableEq (Port Y m) := inferInstance

private theorem coarse_step {X : Type*} [DecidableEq X] {n : ℕ} {w : Wiring X n}
    {r : Port X n} {A : TreeSpace (Port X n) →L[ℂ] TreeSpace (Port X n)} {W : ℝ}
    (e : DecidableEq (Port X n))
    (law : @RootLaw (Port X n) e w.graph w.finiteNeighbors r n A μ)
    (ref : Reference M n) (hz : 0 < M.z.im) (hr : M.ratio n < 1) (split : M.split = false)
    (hw : WordBound M w mass W) :
    ‖@g (Port X n) e A M.z - (1 - M.z*M.G)‖ ≤
      ‖M.z‖ * ‖M.G‖^2 * (M.prefactor n * M.coarseMax n * W) := by
  have he : e = portEq X n := Subsingleton.elim _ _
  rw [he] at law ⊢
  exact FirstReturn.coarse law ref hz hr split (le_max_left _ _) (coarse_max M n)
    (hw.nonneg r) hw

open scoped Classical in
theorem lift_density {r : Port Hex.Index 3}
    {A : TreeSpace (Port Hex.Index 3) →L[ℂ] TreeSpace (Port Hex.Index 3)}
    (law : RootLaw Hex.wiring.graph r 3 A μ) (ref : Reference M 3)
    (hz : 0 < M.z.im) (hr : M.ratio 3 < 1) (split : M.split = false)
    (ho : mass (M.turns 3).1 ≤ o) (hs : mass (M.turns 3).2 ≤ s)
    (hsub : 5 * max o s < 1) :
    ‖g A M.z - (1 - M.z*M.G)‖ ≤
      ‖M.z‖ * ‖M.G‖^2 * (M.prefactor 3 * M.coarseMax 3 * liftBound o s) :=
  coarse_step (w:=Hex.wiring) _ law ref hz hr split (lift_words (mass_row M 3).gauge ho hs hsub)

open scoped Classical in
theorem five_density {q : Color 4 → EuclideanSpace ℝ (Fin 6)} {r : Site q}
    {A : TreeSpace (Site q) →L[ℂ] TreeSpace (Site q)}
    (hq : Gram q) (law : RootLaw (graph q) r 4 A μ) (ref : Reference M 4)
    (hz : 0 < M.z.im) (hr : M.ratio 4 < 1) (split : M.split = false)
    (ho : mass (M.turns 4).1 ≤ o) (hs : mass (M.turns 4).2 ≤ s)
    (hsub : 7 * max o s < 1) :
    ‖g A M.z - (1 - M.z*M.G)‖ ≤
      ‖M.z‖ * ‖M.G‖^2 * (M.prefactor 4 * M.coarseMax 4 * fiveBound o s) :=
  coarse_step (w:=wiring q) _ law ref hz hr split (five_words hq (mass_row M 4).gauge ho hs hsub)

end Virial.Certificate
