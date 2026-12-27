import Virial.ParameterTiles
import Virial.DiskCertificates

/-! The four boundary pieces and the vertical access segment are
covered by the lists whose reference and turn checks passed. -/
noncomputable section
namespace Virial.Grid
open FirstReturn

set_option maxRecDepth 40000
set_option maxHeartbeats 16000000

theorem four_chain : chain 3 fourCurve 0 Records.fourRows = true := by
  decide +kernel

theorem lift_chain : chain 3 liftCurve 0 Records.liftRows = true := by
  decide +kernel

theorem five_chain : chain 4 fiveCurve 0 Records.fiveRows = true := by
  decide +kernel

variable {j : ℕ} {u : ℝ}

theorem four_cover (hj : j < 5) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ∃ a ∈ Records.fourRows, (decode 3 a).domain.has ((fourCurve j).atTime u) ∧
      ∃ M, AtPoint 3 (decode 3 a) ((fourCurve j).atTime u) (fourTrial 0 0 0 0) M ∧
        Controlled 3 M (ceiling 3 true) := by
  obtain ⟨a,ha,hz⟩ := covers four_chain hj hu
  obtain ⟨M,he,hx,hy,hs,hp,hr,hi,ht,_⟩ :=
    Sample.certify (n:=3) (by decide) (fourTrial 0 0 0 0) (row_checked Records.fourRows_ok ha) hz
  exact ⟨a,ha,hz,M,⟨he,hx,hy,hs,hp,hr,hi,ht⟩,ht.weaken (row_limit Records.fourRows_ok ha)⟩

theorem lift_cover (hj : j < 5) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ∃ a ∈ Records.liftRows, (decode 3 a).domain.has ((liftCurve j).atTime u) ∧
      ∃ M, AtPoint 3 (decode 3 a) ((liftCurve j).atTime u) (liftTrial 0 0 0 0) M ∧
        Controlled 3 M (ceiling 3 false) := by
  obtain ⟨a,ha,hz⟩ := covers lift_chain hj hu
  obtain ⟨M,he,hx,hy,hs,hp,hr,hi,ht,_⟩ :=
    Sample.certify (n:=3) (by decide) (liftTrial 0 0 0 0) (row_checked Records.liftRows_ok ha) hz
  exact ⟨a,ha,hz,M,⟨he,hx,hy,hs,hp,hr,hi,ht⟩,ht.weaken (row_limit Records.liftRows_ok ha)⟩

theorem five_cover (hj : j < 5) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ∃ a ∈ Records.fiveRows, (decode 4 a).domain.has ((fiveCurve j).atTime u) ∧
      ∃ M, AtPoint 4 (decode 4 a) ((fiveCurve j).atTime u) (fiveTrial 0 0 0 0) M ∧
        Controlled 4 M (ceiling 4 false) := by
  obtain ⟨a,ha,hz⟩ := covers five_chain hj hu
  obtain ⟨M,he,hx,hy,hs,hp,hr,hi,ht,_⟩ :=
    Sample.certify (n:=4) (by decide) (fiveTrial 0 0 0 0) (row_checked Records.fiveRows_ok ha) hz
  exact ⟨a,ha,hz,M,⟨he,hx,hy,hs,hp,hr,hi,ht⟩,ht.weaken (row_limit Records.fiveRows_ok ha)⟩

end Virial.Grid
