import Virial.DisksFour
import Virial.DisksLift
import Virial.DisksFive
import Virial.ReferenceWords

/-! Simultaneous reference, turn and return estimates over the concrete
closed disks. Each result gives both disk-specific and uniform bounds. -/
noncomputable section
namespace Virial.Grid
open FirstReturn Crystal

theorem val_mono {x y : ℕ} (h : x ≤ y) : val x ≤ val y :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) scale_pos.le

theorem Controlled.weaken {n : ℕ} {M : Model} {a b : Rates}
    (ha : Controlled n M a) (h : within a b = true) : Controlled n M b := by
  obtain ⟨hz,hA,hp,ho,hs,hu,hv⟩ := of_decide_eq_true h
  exact ⟨ha.pathMass.trans (val_mono hz), ha.factor.trans (val_mono hA), ha.subcritical,
    ha.prefactor.trans (val_mono hp), ha.opposite.trans (val_mono ho),
    ha.same.trans (val_mono hs), ha.oddPhase.trans (val_mono hu),
    ha.evenPhase.trans (val_mono hv)⟩

variable {a : ℕ} {z : ℂ}

open scoped Classical in
theorem four_disks {q : Color 3 → EuclideanSpace ℝ (Fin 4)} (hq : Gram q)
    (ha : a ∈ Records.fourRows)
    (hz : (decode 3 a).domain.has z) :
    ∃ M, AtPoint 3 (decode 3 a) z (fourTrial 0 0 0 0) M ∧
      Controlled 3 M (ceiling 3 true) ∧
      WordBound M (wiring q) mass (amount 3 8 319256382 Certificate.sharp Certificate.fourRows
        ((decode 3 a).rates 3).O ((decode 3 a).rates 3).S) ∧
      WordBound M (wiring q) phase (amount 3 8 319256382 Certificate.sharp Certificate.fourRows
        ((decode 3 a).rates 3).U ((decode 3 a).rates 3).V) := by
  obtain ⟨M,hm,hw⟩ := four_words hq (row_checked Records.fourRows_ok ha) hz
  exact ⟨M,hm,hm.turn_rates.weaken (row_limit Records.fourRows_ok ha),hw⟩

theorem lift_disks (ha : a ∈ Records.liftRows)
    (hz : (decode 3 a).domain.has z) :
    ∃ M, AtPoint 3 (decode 3 a) z (liftTrial 0 0 0 0) M ∧
      Controlled 3 M (ceiling 3 false) ∧
      WordBound M Hex.wiring mass (amount 3 8 34302222 Certificate.flat Certificate.liftRows
        ((decode 3 a).rates 3).O ((decode 3 a).rates 3).S) := by
  obtain ⟨M,hm,hw⟩ := lift_words (row_checked Records.liftRows_ok ha) hz
  exact ⟨M,hm,hm.turn_rates.weaken (row_limit Records.liftRows_ok ha),hw⟩

open scoped Classical in
theorem five_disks {q : Color 4 → EuclideanSpace ℝ (Fin 6)} (hq : Gram q)
    (ha : a ∈ Records.fiveRows)
    (hz : (decode 4 a).domain.has z) :
    ∃ M, AtPoint 4 (decode 4 a) z (fiveTrial 0 0 0 0) M ∧
      Controlled 4 M (ceiling 4 false) ∧
      WordBound M (wiring q) mass (amount 4 7 231881912 Certificate.flat Certificate.fiveRows
        ((decode 4 a).rates 4).O ((decode 4 a).rates 4).S) := by
  obtain ⟨M,hm,hw⟩ := five_words hq (row_checked Records.fiveRows_ok ha) hz
  exact ⟨M,hm,hm.turn_rates.weaken (row_limit Records.fiveRows_ok ha),hw⟩

end Virial.Grid
