import Virial.ImageBound
import Virial.CostCases

/-! The rational trials are the complex constants of GraphReturns. -/
namespace Virial.Grid
open FirstReturn

theorem milli_has (x y : ℤ) : (milli x y).has (((x:ℂ) + y*Complex.I)/1000) := by
  have he : ((x:ℂ) + y*Complex.I)/1000 = (milli x y).p.center := by
    rw [div_eq_iff (by norm_num)]
    apply Complex.ext <;> norm_num [milli, Point.center, Q] <;> ring
  rw [he, Box.has, sub_self, norm_zero]
  exact nn _

structure Agrees (t : Trial) (trial : Model) : Prop where
  alpha : t.a.has trial.α
  beta : t.b.has trial.β

theorem rect_agrees : Agrees rectTrial (fourTrial 0 0 0 0) := by
  constructor
  · change (milli 420 (-100)).has ((420-100*Complex.I)/1000)
    simpa [sub_eq_add_neg] using milli_has 420 (-100)
  change (milli 100 (-50)).has ((100-50*Complex.I)/1000)
  simpa [sub_eq_add_neg] using milli_has 100 (-50)

theorem hex_agrees : Agrees hexTrial (liftTrial 0 0 0 0) := by
  constructor
  · change (milli 380 (-110)).has ((380-110*Complex.I)/1000)
    simpa [sub_eq_add_neg] using milli_has 380 (-110)
  change (milli 74 (-107)).has ((74-107*Complex.I)/1000)
  simpa [sub_eq_add_neg] using milli_has 74 (-107)

theorem pent_agrees : Agrees pentTrial (fiveTrial 0 0 0 0) := by
  constructor
  · change (milli 350 (-140)).has ((350-140*Complex.I)/1000)
    simpa [sub_eq_add_neg] using milli_has 350 (-140)
  change (milli 64 (-58)).has ((64-58*Complex.I)/1000)
  simpa [sub_eq_add_neg] using milli_has 64 (-58)

theorem AtPoint.data {n : ℕ} {s : Sample} {z : ℂ} {trial M : Model} {t : Trial}
    (h : AtPoint n s z trial M) (hz : s.domain.has z) (ht : Agrees t trial)
    (hm : 0 < margin s.domain) : Data s.domain (s.box 1) t M :=
  ⟨hm,h.param_box hz,h.root_and_forward.bridge,h.alpha.symm ▸ ht.alpha, h.beta.symm ▸ ht.beta⟩

theorem Sample.good {n : ℕ} {s : Sample} {sharp : Bool} (ok : s.check n sharp = true) :
    0 < margin s.domain := by
  simp only [check, valid, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.1.1.1.1

end Virial.Grid
