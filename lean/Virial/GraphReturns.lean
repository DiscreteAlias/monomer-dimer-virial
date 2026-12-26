import Virial.ReturnCosts
import Virial.HexNetwork

/-!
# Density errors for the three periodic graphs

Each estimate applies to the RootLaw in the thermodynamic theorem.
The trial values match checks/error.py exactly. The scalar word bounds
below use the actual wiring, including every phase of the triangle lift.
-/
noncomputable section
namespace Virial.FirstReturn
open Crystal Spectral MeasureTheory

variable {X : Type*} [DecidableEq X] {n : ℕ} {w : Wiring X n} {r : Port X n}
  {M : Model} {A : TreeSpace (Port X n) →L[ℂ] TreeSpace (Port X n)} {μ : Measure ℝ}

def Model.coarseError (M : Model) (w : Wiring X n) :=
  ‖M.z‖ * ‖M.G‖^2 * (M.prefactor n * M.coarseMax n * M.W w mass)

def Model.sharpError (M : Model) (w : Wiring X 3) :=
  ‖M.z‖ * ‖M.G‖^2 * ((M.allMax mass + (M.prefactor 3 - 1)*M.ordinary mass)*M.W w mass +
    M.prefactor 3*M.allMax phase*M.W w phase)

theorem coarse_exact (law : RootLaw w.graph r n A μ) (ref : Reference M n)
    (hz : 0 < M.z.im) (hr : M.ratio n < 1) (hs : M.split = false) :
    ‖g A M.z - (1 - M.z*M.G)‖ ≤ M.coarseError w := by
  have hw := (mass_row M n).exact_bound hr w
  exact coarse law ref hz hr hs (le_max_left _ _) (coarse_max M n) (hw.nonneg r) hw

theorem sharp_exact {w : Wiring X 3} {r : Port X 3}
    {A : TreeSpace (Port X 3) →L[ℂ] TreeSpace (Port X 3)}
    (law : RootLaw w.graph r 3 A μ) (ref : Reference M 3)
    (hz : 0 < M.z.im) (hr : M.ratio 3 < 1) (hs : M.split = true) :
    ‖g A M.z - (1 - M.z*M.G)‖ ≤ M.sharpError w := by
  have hw := (mass_row M 3).exact_bound hr w
  have hp := (phase_row M 3).exact_bound hr w
  exact sharp law ref hz hr (sharp_max hs) (all_nn _ _) (ordinary_nn _ _) (all_nn _ _)
    (hw.nonneg r) (hp.nonneg r) hw hp

def fourTrial (z G h : ℂ) (v : ℕ → ℂ) : Model :=
  ⟨z,G,h,v,(420-100*Complex.I)/1000,(100-50*Complex.I)/1000,true⟩

def liftTrial (z G h : ℂ) (v : ℕ → ℂ) : Model :=
  ⟨z,G,h,v,(380-110*Complex.I)/1000,(74-107*Complex.I)/1000,false⟩

def fiveTrial (z G h : ℂ) (v : ℕ → ℂ) : Model :=
  ⟨z,G,h,v,(350-140*Complex.I)/1000,(64-58*Complex.I)/1000,false⟩

open scoped Classical in
theorem four {q : Color 3 → EuclideanSpace ℝ (Fin 4)} {r : Site q}
    {A : TreeSpace (Site q) →L[ℂ] TreeSpace (Site q)}
    (law : RootLaw (graph q) r 3 A μ) {z G h : ℂ} {v : ℕ → ℂ}
    (ref : Reference (fourTrial z G h v) 3) (hz : 0 < z.im)
    (hr : (fourTrial z G h v).ratio 3 < 1) :
    ‖g A z - (1 - z*G)‖ ≤ (fourTrial z G h v).sharpError (wiring q) :=
  sharp_exact (w:=wiring q) law ref hz hr rfl

/-- Resolve equality on the center first, as in the generic block proof. -/
private def portEq (Y : Type*) [DecidableEq Y] (m : ℕ) :
    DecidableEq (Port Y m) := inferInstance

private theorem coarse_transport (e : DecidableEq (Port X n))
    (law : @RootLaw (Port X n) e w.graph w.finiteNeighbors r n A μ)
    (ref : Reference M n) (hz : 0 < M.z.im) (hr : M.ratio n < 1) (hs : M.split = false) :
    ‖@g (Port X n) e A M.z - (1 - M.z*M.G)‖ ≤ M.coarseError w := by
  have hd : e = portEq X n := Subsingleton.elim _ _
  rw [hd] at law ⊢
  exact coarse_exact (w:=w) law ref hz hr hs

open scoped Classical in
theorem lift {r : Port Hex.Index 3}
    {A : TreeSpace (Port Hex.Index 3) →L[ℂ] TreeSpace (Port Hex.Index 3)}
    (law : RootLaw Hex.wiring.graph r 3 A μ) {z G h : ℂ} {v : ℕ → ℂ}
    (ref : Reference (liftTrial z G h v) 3) (hz : 0 < z.im)
    (hr : (liftTrial z G h v).ratio 3 < 1) :
    ‖g A z - (1 - z*G)‖ ≤ (liftTrial z G h v).coarseError Hex.wiring :=
  coarse_transport (w:=Hex.wiring) _ law ref hz hr rfl

open scoped Classical in
theorem five {q : Color 4 → EuclideanSpace ℝ (Fin 6)} {r : Site q}
    {A : TreeSpace (Site q) →L[ℂ] TreeSpace (Site q)}
    (law : RootLaw (graph q) r 4 A μ) {z G h : ℂ} {v : ℕ → ℂ}
    (ref : Reference (fiveTrial z G h v) 4) (hz : 0 < z.im)
    (hr : (fiveTrial z G h v).ratio 4 < 1) :
    ‖g A z - (1 - z*G)‖ ≤ (fiveTrial z G h v).coarseError (wiring q) :=
  coarse_exact (w:=wiring q) law ref hz hr rfl

end Virial.FirstReturn
