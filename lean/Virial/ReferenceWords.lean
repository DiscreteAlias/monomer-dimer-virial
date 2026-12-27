import Virial.SampleCode
import Virial.FixedReturn
import Virial.GraphReturns

/-! The reference data and the word bounds hold together for a single
solution at each parameter. The same solution works for every first
edge and truncation, including the phase estimate in dimension four. -/
noncomputable section
namespace Virial.Grid
open FirstReturn Crystal

def amount (n h C : ℕ) (m : Certificate.Mode) (rows : List (List ℕ)) (O S : ℕ) :=
  val (Certificate.Fixed.total n h C m rows O S Q)

structure AtPoint (n : ℕ) (s : Sample) (z : ℂ) (trial M : Model) : Prop where
  param : M.z = z
  alpha : M.α = trial.α
  beta : M.β = trial.β
  mode : M.split = trial.split
  upper : 0 < M.z.im
  equations : Reference M n
  root_and_forward : Inside s n M
  turn_rates : Controlled n M (s.rates n)

variable {s : Sample} {z : ℂ}

open scoped Classical in
theorem four_words {q : Color 3 → EuclideanSpace ℝ (Fin 4)} (hq : Gram q)
    (ok : s.check 3 true = true)
    (hz : s.domain.has z) :
    ∃ M, AtPoint 3 s z (fourTrial 0 0 0 0) M ∧
      WordBound M (wiring q) mass (amount 3 8 319256382 Certificate.sharp Certificate.fourRows
        (s.rates 3).O (s.rates 3).S) ∧
      WordBound M (wiring q) phase (amount 3 8 319256382 Certificate.sharp Certificate.fourRows
        (s.rates 3).U (s.rates 3).V) := by
  obtain ⟨M,he,hx,hy,hs,hp,hr,hi,ht,ho,hu⟩ :=
    Sample.certify (s:=s) (n:=3) (by decide) (fourTrial 0 0 0 0) ok hz
  refine ⟨M,⟨he,hx,hy,hs,hp,hr,hi,ht⟩,?_⟩
  constructor
  · exact Certificate.Fixed.four_scaled hq (mass_row M 3).gauge ht.opposite ht.same ho
  exact Certificate.Fixed.four_scaled hq (phase_row M 3).gauge ht.oddPhase ht.evenPhase (hu rfl)

theorem lift_words (ok : s.check 3 false = true)
    (hz : s.domain.has z) :
    ∃ M, AtPoint 3 s z (liftTrial 0 0 0 0) M ∧
      WordBound M Hex.wiring mass (amount 3 8 34302222 Certificate.flat Certificate.liftRows
        (s.rates 3).O (s.rates 3).S) := by
  obtain ⟨M,he,hx,hy,hs,hp,hr,hi,ht,ho,hu⟩ :=
    Sample.certify (s:=s) (n:=3) (by decide) (liftTrial 0 0 0 0) ok hz
  refine ⟨M,⟨he,hx,hy,hs,hp,hr,hi,ht⟩,?_⟩
  exact Certificate.Fixed.lift_scaled (mass_row M 3).gauge ht.opposite ht.same ho

open scoped Classical in
theorem five_words {q : Color 4 → EuclideanSpace ℝ (Fin 6)} (hq : Gram q)
    (ok : s.check 4 false = true)
    (hz : s.domain.has z) :
    ∃ M, AtPoint 4 s z (fiveTrial 0 0 0 0) M ∧
      WordBound M (wiring q) mass (amount 4 7 231881912 Certificate.flat Certificate.fiveRows
        (s.rates 4).O (s.rates 4).S) := by
  obtain ⟨M,he,hx,hy,hs,hp,hr,hi,ht,ho,hu⟩ :=
    Sample.certify (s:=s) (n:=4) (by decide) (fiveTrial 0 0 0 0) ok hz
  refine ⟨M,⟨he,hx,hy,hs,hp,hr,hi,ht⟩,?_⟩
  exact Certificate.Fixed.five_scaled hq (mass_row M 4).gauge ht.opposite ht.same ho

end Virial.Grid
