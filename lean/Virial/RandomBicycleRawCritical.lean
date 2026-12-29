import Virial.RandomBicycleRestrictions
import Virial.RandomBicycleLocal
import Virial.RandomBicycleConcentration
import Virial.RandomBicycleEncoding

/-!
# The critical moment for a fixed-size noisy lift

This equality is prior to asymptotic template grouping. The same
prescription on the union supplies both support weights. A common
edge is charged only once by the local probability.
-/
noncomputable section
open Finset
namespace Virial.RandomMatching.Bicycle
open Inverse.Estimation Inverse.Lift Inverse.Noise Inverse.Bass

theorem raw_critical {n d : ℕ} (P : Law (Pairing n d)) {m : ℕ} (hm : m ≤ n*d) (t : ℕ) :
    expectation (raw P m hm) (fun p => cross t p (critical p)) =
    ∑ z : Pair n d, ∑ q ∈ reps (z.1 ∪ z.2),
      (expectation P (fun p => ∑ R ∈ (z.1 ∪ z.2).powerset, designation p q (z.1 ∪ z.2) R m)) *
        criticalTerm t z q := by
  rw [critical_restriction]
  exact sum_congr rfl fun z _ => sum_congr rfl fun q _ => by rw [local_probability]

theorem nine_critical (F : Base 9) (N : ℕ) :
    expectation (beforeNine F N) (fun p => cross (order N) p (critical p)) =
    ∑ z : Pair (sheets N) 9, ∑ q ∈ reps (z.1 ∪ z.2),
      (expectation (canonical F (by decide) (sheets N)) fun p =>
        ∑ R ∈ (z.1 ∪ z.2).powerset, designation p q (z.1 ∪ z.2) R (removed (sheets N) 9 keep)) *
      criticalTerm (order N) z q :=
  raw_critical _ (removed_le _ _ keep_pos.le) _

end Virial.RandomMatching.Bicycle
