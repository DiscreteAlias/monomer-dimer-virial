import Virial.RandomBicycleRestrictions
import Virial.RandomBicycleMoment

/-! Enumerate legal labelled restrictions once, including both supports
of an ordered pair. These tables do not depend on the law of the lift. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle
open Inverse.Estimation Inverse.Lift

variable {n t : ℕ}

abbrev Datum (n : ℕ) := EdgeSet n 9 × Pairing n 9
abbrev Joint (n : ℕ) := Pair n 9 × Pairing n 9
abbrev Kind (n : ℕ) := Pairing n 9 → Pair n 9 → Prop

def scan {ι : Type} [Fintype ι] (edges : ι → EdgeSet n 9)
    (test : Pairing n 9 → Finset ι) : Finset (ι × Pairing n 9) :=
  univ.filter fun a => a.2 ∈ reps (edges a.1) ∧ a.1 ∈ test a.2

def oneTable (n t : ℕ) : Finset (Datum n) :=
  scan id (fun p : Pairing n 9 => family p t)

def twoTable (t : ℕ) (K : Kind n) : Finset (Joint n) :=
  scan (fun z : Pair n 9 => z.1 ∪ z.2) (fun p => selected t p (K p))

def localKind (K : Kind n) :=
  ∀ (z : Pair n 9) (p q : Pairing n 9), (∀ x ∈ z.1 ∪ z.2, p x = q x) → (K p z ↔ K q z)

theorem apart_local : localKind (apart (n := n) (d := 9)) := by
  intro z p q h
  have h1 : ∀ x ∈ z.1, p x = q x := fun x hx => h x (mem_union_left _ hx)
  have h2 : ∀ x ∈ z.2, p x = q x := fun x hx => h x (mem_union_right _ hx)
  rw [apart,apart,same_vertices h1,same_vertices h2]

theorem critical_local : localKind (critical (n := n) (d := 9)) := by
  intro z p q h
  have h1 : ∀ x ∈ z.1, p x = q x := fun x hx => h x (mem_union_left _ hx)
  have h2 : ∀ x ∈ z.2, p x = q x := fun x hx => h x (mem_union_right _ hx)
  rw [critical,critical,same_vertices h1,same_vertices h2,same_vertices h]

theorem high_local : localKind (high (n := n) (d := 9)) := by
  intro z p q h
  rw [high,high,same_vertices h]

theorem one_row {a : Datum n} (ha : a ∈ oneTable n t) :
    a.2 ∈ reps a.1 ∧ a.1 ∈ family a.2 t := (mem_filter.mp ha).2

theorem two_row {a : Joint n} {K : Kind n} (ha : a ∈ twoTable t K) :
    a.2 ∈ reps (a.1.1 ∪ a.1.2) ∧ a.1.1 ∈ family a.2 t ∧
    a.1.2 ∈ family a.2 t ∧ K a.2 a.1 := by
  simpa only [twoTable,scan,mem_filter,mem_univ,true_and,selected,mem_product,and_assoc] using ha

theorem joint_size {a : Joint n} {K : Kind n} (ha : a ∈ twoTable t K) :
    (a.1.1 ∪ a.1.2).card ≤ 2*t := by
  obtain ⟨_,hl,hr,_⟩ := two_row ha
  exact (card_union_le _ _).trans
    (by rw [two_mul]; exact Nat.add_le_add (mem_family.mp hl).2.2 (mem_family.mp hr).2.2)

def wordMass (P : Law (Pairing n 9)) (a : Datum n) := Inverse.Lift.weight P a.2 a.1
def jointMass (P : Law (Pairing n 9)) (a : Joint n) :=
  Inverse.Lift.weight P a.2 (a.1.1 ∪ a.1.2)

theorem table_sum {ι : Type} [Fintype ι] (P : Law (Pairing n 9))
    (edges : ι → EdgeSet n 9) (test : Pairing n 9 → Finset ι)
    (f : ι × Pairing n 9 → ℝ)
    (h : ∀ i, Reads (edges i) (fun p => if i ∈ test p then f (i,p) else 0)) :
    expectation P (fun p => ∑ i ∈ test p, f (i,p)) =
      ∑ a ∈ scan edges test,
          Inverse.Lift.weight P a.2 (edges a.1) * f a := by
  have he : expectation P (fun p => ∑ i ∈ test p, f (i,p)) =
      ∑ i, expectation P (fun p => if i ∈ test p then f (i,p) else 0) := by
    have hm (p : Pairing n 9) : (∑ i ∈ test p, f (i,p)) =
        ∑ i, if i ∈ test p then f (i,p) else 0 := by
      rw [← sum_filter]
      exact sum_congr (by ext; simp) fun _ _ => rfl
    simp only [expectation,hm,mul_sum]
    rw [sum_comm]
  rw [he,scan,sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [restrict_expectation P (h i)]
  have he' : reps (edges i) = univ.filter (fun p => p ∈ reps (edges i)) := by ext; simp
  conv_lhs => rw [he']
  rw [sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hm : p ∈ reps (edges i) <;> by_cases ht : i ∈ test p <;> simp [hm,ht]

set_option maxHeartbeats 600000 in
theorem one_sum (P : Law (Pairing n 9)) (t : ℕ) (f : Datum n → ℝ)
    (hf : ∀ s, Reads s (fun p => f (s,p))) :
    expectation P (fun p => ∑ s ∈ family p t, f (s,p)) =
      ∑ a ∈ oneTable n t, wordMass P a * f a := by
  have h := table_sum P id (fun p => family p t) f (by
    intro i p q he
    change ∀ x ∈ i, p x = q x at he
    have h1 : f (i,p) = f (i,q) := hf i p q he
    simp only [mem_family,same_support he,h1])
  exact h

set_option maxHeartbeats 600000 in
theorem two_sum (P : Law (Pairing n 9)) (t : ℕ) {K : Kind n} (hk : localKind K)
    (f : Joint n → ℝ) (hf : ∀ z : Pair n 9, Reads (z.1 ∪ z.2) (fun p => f (z,p))) :
    expectation P (fun p => ∑ z ∈ selected t p (K p), f (z,p)) =
      ∑ a ∈ twoTable t K, jointMass P a * f a := by
  have h := table_sum P (fun z : Pair n 9 => z.1 ∪ z.2)
    (fun p => selected t p (K p)) f (by
      intro i p q he
      have hl : ∀ x ∈ i.1, p x = q x := fun x hx => he _ (mem_union_left _ hx)
      have hr : ∀ x ∈ i.2, p x = q x := fun x hx => he _ (mem_union_right _ hx)
      have h1 : f (i,p) = f (i,q) := hf i p q he
      simp only [selected,mem_filter,mem_product,mem_family,same_support hl,same_support hr,
        h1,hk i p q he])
  exact h

def value (t : ℕ) (a : Datum n) := weight t a.2 a.1
def jointValue (t : ℕ) (a : Joint n) := weight t a.2 a.1.1 * weight t a.2 a.1.2

theorem single_exact (P : Law (Pairing n 9)) (t : ℕ) :
    expectation P (statistic t) = ∑ a ∈ oneTable n t, wordMass P a * value t a :=
  one_sum P t (value t) (fun _ _ _ h => same_weight h t)

theorem pair_exact (P : Law (Pairing n 9)) (t : ℕ) {K : Kind n} (hk : localKind K) :
    expectation P (fun p => cross t p (K p)) =
      ∑ a ∈ twoTable t K, jointMass P a * jointValue t a := by
  refine two_sum P t hk (jointValue t) ?_
  intro i p q h
  have hl : ∀ x ∈ i.1, p x = q x := fun x hx => h _ (mem_union_left _ hx)
  have hr : ∀ x ∈ i.2, p x = q x := fun x hx => h _ (mem_union_right _ hx)
  exact congrArg₂ (· * ·) (same_weight hl t) (same_weight hr t)

theorem count_exact (P : Law (Pairing n 9)) (t : ℕ) :
    expectation P (count t) = (∑ a ∈ oneTable n t, wordMass P a) +
      ∑ a ∈ twoTable t high, jointMass P a := by
  have h1 := one_sum P t (fun _ => 1) (fun _ _ _ _ => rfl)
  have h2 := two_sum P t high_local (fun _ => 1) (fun _ _ _ _ => rfl)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h1 h2
  rw [← h1,← h2]
  simp only [expectation,count,mul_add,sum_add_distrib]

end Virial.RandomMatching.Bicycle
