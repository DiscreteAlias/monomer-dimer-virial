import Virial.RandomCenter

/-!
# The centered second moment of the circuit count

Identical circuits contribute the diagonal. Distinct circuits meeting in
an edge have an exceptional union and give a vanishing error.
-/
noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching

variable {r : ℕ}

theorem circuit_square_limit (hr : 3 ≤ r) (d : ℕ) :
    Tendsto (fun n => pairAvg (fun p : Pairing n r => (circuitCount p d)^2))
      atTop (𝓝 (center r d + center r d * center r d)) := by
  have hx : Bdd (fun n (p : Pairing n r) => apart (circuits p d) (circuits p d)) :=
    bdd_apart (a := d) (b := d) hr (fun _ p => circuits p d) (fun _ p => circuits p d)
      (fun _ p => circuits_sub p d) (fun _ p => circuits_sub p d)
  have hb := bdd_circuit hr d
  have he := tiny_of_clean hr (2*d) ((hb.pow 2).sub (hb.add hx))
    (fun n p h => sub_eq_zero.mpr (pointed_square h))
  have hm := cMean_limit hr d
  have ha := (circuit_apart_error hr d).add (hm.mul hm)
  simp only [sub_add_cancel, zero_add] at ha
  have ht := he.avg.add (hm.add ha)
  simp only [pairAvg_sub, pairAvg_add, cMean, sub_add_cancel, zero_add] at ht
  exact ht

theorem circuit_variance_limit (hr : 3 ≤ r) (d : ℕ) :
    Tendsto (fun n => pairAvg (fun p : Pairing n r => (circuitCount p d - center r d)^2))
      atTop (𝓝 (center r d)) := by
  have e (n : ℕ) :
      pairAvg (fun p : Pairing n r => (circuitCount p d - center r d)^2) =
      pairAvg (fun p : Pairing n r => (circuitCount p d)^2) -
      2*center r d * cMean n r d + (center r d)^2 := by
    have h (p : Pairing n r) : (circuitCount p d - center r d)^2 =
        (circuitCount p d)^2 - 2*center r d * circuitCount p d + (center r d)^2 := by ring
    simp only [h, pairAvg_add, pairAvg_sub, pairAvg_const, pairAvg_mul, cMean]
  simp only [e]
  have ht := ((circuit_square_limit hr d).sub
      ((cMean_limit hr d).const_mul (2 * center r d))).add_const ((center r d)^2)
  convert ht using 2
  ring

end Virial.RandomMatching
