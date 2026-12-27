import Virial.ReturnLimit

/-!
# The two first-return bounds used in the three contour checks

All costs here come from the two trial levels. The remaining input W
concerns only scalar nonbacktracking walks on the actual centers.
-/
noncomputable section
namespace Virial.FirstReturn
open Crystal Spectral MeasureTheory

variable {X : Type*} [DecidableEq X] {n : ℕ} {w : Wiring X n} {r : Port X n}
  {M : Model} {A : TreeSpace (Port X n) →L[ℂ] TreeSpace (Port X n)} {μ : Measure ℝ}
  {B C V₀ V₁ W W' : ℝ}

/-- Coarse cost tests. There is no phase histogram in this case. -/
def Coarse (M : Model) (n : ℕ) (B : ℝ) :=
  size (missing M.z M.h) ≤ B ∧
    ∀ k ≤ n, size (present M.z M.h M.α M.β k n) ≤ B

/-- Flattening a disk preserves the joint bound even when separate
maxima for the two parts would occur at different k. -/
theorem coarse_allowance (hB : 0 ≤ B) (hs : M.split = false) (hc : Coarse M n B)
    (hw : WordBound M w mass W) (ex : Bool) :
    Allowance M w ex (W*B) := by
  intro x m S D hh
  let t := M.turns n
  have hn : w.mate x ≠ x := fun he => mate_ne w x (congrArg ctr he)
  have ht : Nonneg t := weight_nonneg _ _ _
  have hd (y : Port X n) (he : ctr y = ctr x) : phase (D y) ≤ 0 ∧ mass (D y) ≤ B := by
    rcases hh y he with h|⟨k,T,hk,h⟩
    · rw [h]
      simpa [phase, mass, Model.miss, Model.round, hs] using hc.1
    · simp only [Model.allowed, hs, Bool.false_eq_true, if_false] at hk
      rw [h, hk.2]
      simpa [phase, mass, Model.cost, Model.round, hs] using hc.2 k hk.1
  have h₁ := compare (gauge_phase t) (le_refl 0) x D (fun y he => (hd y he).1)
    m (insert (ctr x) S) x (Or.inl rfl) hn
  rw [mul_zero] at h₁
  have h₂ := compare (gauge_mass ht) hB x D (fun y he => (hd y he).2)
    m (insert (ctr x) S) x (Or.inl rfl) hn
  exact (add_le_add h₁ (h₂.trans (mul_le_mul_of_nonneg_right (hw x m) hB))).trans_eq
    (zero_add _)

theorem coarse (law : RootLaw w.graph r n A μ) (ref : Reference M n)
    (hz : 0 < M.z.im) (hr : M.ratio n < 1) (hs : M.split = false)
    (hb : 0 ≤ B) (hc : Coarse M n B) (hn : 0 ≤ W) (hw : WordBound M w mass W) :
    ‖g A M.z - (1 - M.z*M.G)‖ ≤ ‖M.z‖ * ‖M.G‖^2 * (M.prefactor n * B * W) := by
  refine (density_bound law ref hz hr (mul_nonneg hn hb)
    (coarse_allowance hb hs hc hw false) (coarse_allowance hb hs hc hw true)).trans_eq ?_
  unfold Model.error
  ring

/-- For a complete passage use V₀. For the immediate root departure
also allow the two exceptional values. -/
def Sharp (M : Model) (C V₀ V₁ : ℝ) : Prop :=
  ∀ (ex : Bool) (d : Disk), M.cases 3 ex d →
    phase d ≤ C ∧ mass d ≤ if ex then V₁ else V₀

theorem sharp {w : Wiring X 3} {r : Port X 3}
    {A : TreeSpace (Port X 3) →L[ℂ] TreeSpace (Port X 3)}
    (law : RootLaw w.graph r 3 A μ) (ref : Reference M 3)
    (hz : 0 < M.z.im) (hr : M.ratio 3 < 1) (hs : Sharp M C V₀ V₁)
    (hc : 0 ≤ C) (h₀ : 0 ≤ V₀) (h₁ : 0 ≤ V₁)
    (hn : 0 ≤ W) (hp : 0 ≤ W')
    (hw : WordBound M w mass W) (hw' : WordBound M w phase W') :
    ‖g A M.z - (1 - M.z*M.G)‖ ≤ ‖M.z‖ * ‖M.G‖^2 *
      ((V₁ + (M.prefactor 3 - 1)*V₀)*W + M.prefactor 3*C*W') := by
  refine (density_bound law ref hz hr (add_nonneg (mul_nonneg hp hc) (mul_nonneg hn h₀))
    (allowance hc h₀ (hs false) hw' hw) (allowance hc h₁ (hs true) hw' hw)).trans_eq ?_
  unfold Model.error
  ring

end Virial.FirstReturn
