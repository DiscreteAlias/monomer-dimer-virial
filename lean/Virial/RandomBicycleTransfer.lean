import Virial.RandomBicycleTables
import Virial.RandomBicycleLists
import Virial.RandomBicycleProductLaw

/-! Transfer all labelled moment tables to nonrandom slot products.
No independence of two separate lift restrictions is assumed. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace Virial.RandomMatching.Bicycle
open Inverse.Estimation Inverse.Lift Inverse.Bass

variable {N n b t : ℕ} {u v : Inverse.Stub n 9 → Fin b}
  {P : Law (Pairing n 9)} {M : ℝ}

def baseMass (N : ℕ) (u v : Inverse.Stub n 9 → Fin b) (a : Datum n) :=
  slotMass N u v a.2 a.1

def bothMass (N : ℕ) (u v : Inverse.Stub n 9 → Fin b) (a : Joint n) :=
  slotMass N u v a.2 (a.1.1 ∪ a.1.2)

def baseTotal (N : ℕ) (u v : Inverse.Stub n 9 → Fin b) (t : ℕ) :=
  ∑ a ∈ oneTable n t, baseMass N u v a

def bothTotal (N : ℕ) (u v : Inverse.Stub n 9 → Fin b) (t : ℕ) (K : Kind n) :=
  ∑ a ∈ twoTable t K, bothMass N u v a

def signedBase (N : ℕ) (u v : Inverse.Stub n 9 → Fin b) (t : ℕ) :=
  ∑ a ∈ oneTable n t, baseMass N u v a * value t a

def signedBoth (N : ℕ) (u v : Inverse.Stub n 9 → Fin b) (t : ℕ) (K : Kind n) :=
  ∑ a ∈ twoTable t K, bothMass N u v a * jointValue t a

def tariff (t : ℕ) : ℝ := 1 + 280*((2*t:ℕ):ℝ)^2

theorem tariff_large (t : ℕ) : 1 ≤ tariff t := by
  unfold tariff
  exact le_add_of_nonneg_right (by positivity)

def Pricing (N : ℕ) (u v : Inverse.Stub n 9 → Fin b) (t : ℕ)
    (P : Law (Pairing n 9)) :=
  ∀ (p : Pairing n 9) (s : EdgeSet n 9), s.card ≤ 2*t →
    Near (tariff t / N) (Inverse.Lift.weight P p s) (slotMass N u v p s)

theorem eventual_pricing (F : Base 9) (hF : F.order = 48) :
    ∀ᶠ N in atTop, ∃ (b : ℕ) (u v : Inverse.Stub (sheets N) 9 → Fin b),
      Nonempty (Ports F N u v) ∧ Pricing N u v (order N) (beforeNine F N) := by
  filter_upwards [nine_local_estimate F hF] with N h
  obtain ⟨b,u,v,_,hp,he⟩ := h
  refine ⟨b,u,v,hp,fun p s hs => (he p s hs).mono ?_⟩
  rw [loss,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Nat.cast_nonneg _)

theorem Pricing.single (h : Pricing N u v t P) {a : Datum n} (ha : a ∈ oneTable n t) :
    Near (tariff t / N) (wordMass P a) (baseMass N u v a) :=
  h _ _ ((mem_family.mp (one_row ha).2).2.2.trans (by omega))

theorem Pricing.pair (h : Pricing N u v t P) {K : Kind n} {a : Joint n}
    (ha : a ∈ twoTable t K) :
    Near (tariff t / N) (jointMass P a) (bothMass N u v a) :=
  h _ _ (joint_size ha)

def Pricing.meanList (h : Pricing N u v t P)
    (hm : tariff t * (baseTotal N u v t * polyWeight t) ≤ M * oneCost t N) :
    Patterns N M (oneCost t N) (expectation P (statistic t)) (signedBase N u v t) :=
  Patterns.weighted (oneTable n t) (wordMass P) (baseMass N u v) (value t)
    (tariff_large _) (single_exact P t) rfl (fun _ ha => h.single ha)
    (fun _ ha => weight_bound (one_row ha).2) hm

theorem joint_value_bound {K : Kind n} {a : Joint n} (ha : a ∈ twoTable t K) :
    |jointValue t a| ≤ polyWeight t ^ 2 := by
  obtain ⟨_,hl,hr,_⟩ := two_row ha
  rw [jointValue,abs_mul,sq]
  exact mul_le_mul (weight_bound hl) (weight_bound hr) (abs_nonneg _)
    ((abs_nonneg _).trans (weight_bound hl))

def Pricing.pairList (h : Pricing N u v t P) {K : Kind n} (hk : localKind K)
    (hm : tariff t * (bothTotal N u v t K * polyWeight t ^ 2) ≤ M * (oneCost t N)^2) :
    Patterns N M ((oneCost t N)^2) (expectation P (fun p => cross t p (K p)))
      (signedBoth N u v t K) :=
  Patterns.weighted (twoTable t K) (jointMass P) (bothMass N u v) (jointValue t)
    (tariff_large _) (pair_exact P t hk) rfl (fun _ ha => h.pair ha)
    (fun _ ha => joint_value_bound ha) hm

theorem Pricing.count_bound (h : Pricing N u v t P) :
    expectation P (count t) ≤
      (1 + tariff t / N) * (baseTotal N u v t + bothTotal N u v t high) := by
  rw [count_exact,mul_add]
  exact add_le_add (Near.sum (S := oneTable n t) (fun _ ha => h.single ha)).le
    (Near.sum (S := twoTable t high) (fun _ ha => h.pair ha)).le

end Virial.RandomMatching.Bicycle
