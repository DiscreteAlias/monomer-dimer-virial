import Virial.ImageTrial
import Virial.DiskCertificates

/-! From a root law to an enclosure of g for every point in each
stored disk. The reference solution, trial, word bounds and rounding
are internal. No inequalities about the physical density are assumed. -/
noncomputable section
namespace Virial.Grid
open Crystal Spectral FirstReturn MeasureTheory

variable {X : Type*} [DecidableEq X] {n : ℕ} {w : Wiring X n} {r : Port X n}
  {s : Sample} {M trial : Model} {z : ℂ} {μ : Measure ℝ}
  {A : TreeSpace (Port X n) →L[ℂ] TreeSpace (Port X n)}

theorem sharp_image {w : Wiring X 3} {r : Port X 3}
    {A : TreeSpace (Port X 3) →L[ℂ] TreeSpace (Port X 3)}
    (law : RootLaw w.graph r 3 A μ) (h : AtPoint 3 s z (fourTrial 0 0 0 0) M)
    (hz : s.domain.has z) (hm : 0 < margin s.domain)
    {W W' : ℕ} (hw : WordBound M w mass (val W)) (hp : WordBound M w phase (val W')) :
    (s.image (s.sharpSum (s.rates 3).P W W')).has (g A z) := by
  have hd := h.data hz rect_agrees hm
  have he := FirstReturn.sharp law h.equations h.upper h.turn_rates.subcritical
    (hd.sharp_ok h.mode) (nn _) (nn _) (nn _) (nn _) (nn _) hw hp
  apply h.enclose hz (sharp_up h W W')
  rw [← h.param]
  exact he

theorem coarse_image (law : RootLaw w.graph r n A μ) (h : AtPoint n s z trial M)
    (hz : s.domain.has z) (hm : 0 < margin s.domain) {t : Trial}
    (ht : Agrees t trial) (hs : trial.split = false) (access : Bool)
    {W : ℕ} (hw : WordBound M w mass (val W)) :
    (s.image (s.coarseSum t n access (s.rates n).P W)).has (g A z) := by
  have hd := h.data hz ht hm
  have ref : Reference (useTrial M access) n :=
    ⟨h.equations.root, h.equations.entry, h.equations.step⟩
  have he := FirstReturn.coarse (M:=useTrial M access) (w:=w) (W:=val W) law ref
    h.upper h.turn_rates.subcritical (h.mode.trans hs) (nn _) (hd.coarse_ok n access) (nn _)
    (fun x j => hw x j)
  apply h.enclose hz (coarse_up h t access W)
  rw [← h.param]
  exact he

private def portEq (Y : Type*) [DecidableEq Y] (m : ℕ) :
    DecidableEq (Port Y m) := inferInstance

theorem coarse_transport (e : DecidableEq (Port X n))
    (law : @RootLaw (Port X n) e w.graph w.finiteNeighbors r n A μ)
    (h : AtPoint n s z trial M) (hz : s.domain.has z) (hm : 0 < margin s.domain)
    {t : Trial} (ht : Agrees t trial) (hs : trial.split = false) (access : Bool)
    {W : ℕ} (hw : WordBound M w mass (val W)) :
    (s.image (s.coarseSum t n access (s.rates n).P W)).has (@g (Port X n) e A z) := by
  have hd : e = portEq X n := Subsingleton.elim _ _
  rw [hd] at law ⊢
  exact coarse_image (w:=w) law h hz hm ht hs access hw

variable {a : ℕ}

open scoped Classical in
theorem four_image {q : Color 3 → EuclideanSpace ℝ (Fin 4)} {r : Site q}
    {A : TreeSpace (Site q) →L[ℂ] TreeSpace (Site q)}
    (hq : Gram q) (law : RootLaw (graph q) r 3 A μ)
    (ha : a ∈ Records.fourRows) (hz : (decode 3 a).domain.has z) :
    (fourImage a).has (g A z) := by
  obtain ⟨M,h,_,hw,hp⟩ := four_disks hq ha hz
  exact sharp_image (w:=wiring q) law h hz (Sample.good (row_checked Records.fourRows_ok ha)) hw hp

open scoped Classical in
theorem lift_checked {r : Port Hex.Index 3}
    {A : TreeSpace (Port Hex.Index 3) →L[ℂ] TreeSpace (Port Hex.Index 3)}
    (law : RootLaw Hex.wiring.graph r 3 A μ)
    (ok : (decode 3 a).check 3 false = true) (hz : (decode 3 a).domain.has z) :
    (liftImage a).has (g A z) := by
  obtain ⟨M,h,hw⟩ := lift_words ok hz
  exact coarse_transport (w:=Hex.wiring) _ law h hz (Sample.good ok)
    hex_agrees rfl (decide ((tile a).side = 4)) hw

open scoped Classical in
theorem lift_image {r : Port Hex.Index 3}
    {A : TreeSpace (Port Hex.Index 3) →L[ℂ] TreeSpace (Port Hex.Index 3)}
    (law : RootLaw Hex.wiring.graph r 3 A μ)
    (ha : a ∈ Records.liftRows) (hz : (decode 3 a).domain.has z) :
    (liftImage a).has (g A z) :=
  lift_checked law (row_checked Records.liftRows_ok ha) hz

open scoped Classical in
theorem five_image {q : Color 4 → EuclideanSpace ℝ (Fin 6)} {r : Site q}
    {A : TreeSpace (Site q) →L[ℂ] TreeSpace (Site q)}
    (hq : Gram q) (law : RootLaw (graph q) r 4 A μ)
    (ha : a ∈ Records.fiveRows) (hz : (decode 4 a).domain.has z) :
    (fiveImage a).has (g A z) := by
  obtain ⟨M,h,_,hw⟩ := five_disks hq ha hz
  exact coarse_image (w:=wiring q) law h hz (Sample.good (row_checked Records.fiveRows_ok ha))
    pent_agrees rfl (decide ((tile a).side = 4)) hw

end Virial.Grid
