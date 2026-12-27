import Virial.RandomSquare

/-!
# Row restrictions on a finite set of labelled stubs
-/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching

variable {n r e : ℕ}

/-- No occupied row is a singleton. -/
def Eligible (s : Finset (Fin n × Fin r)) : Prop :=
  ∀ i : Fin n, (s.filter (fun a => a.1 = i)).card ≠ 1

/-- Every occupied row contains exactly two stubs. -/
def DoubleRows (s : Finset (Fin n × Fin r)) : Prop :=
  ∀ i : Fin n, (s.filter (fun a => a.1 = i)).card = 0 ∨
    (s.filter (fun a => a.1 = i)).card = 2

def eligibleSets (n r e : ℕ) : Finset (Finset (Fin n × Fin r)) :=
  univ.filter (fun s => s.card = e ∧ Eligible s)

def doubleSets (n r e : ℕ) : Finset (Finset (Fin n × Fin r)) :=
  univ.filter (fun s => s.card = e ∧ DoubleRows s)

def eligiblePairs (p : Pairing n r) (e : ℕ) : Finset (Finset (Fin n × Fin r)) :=
  (eligibleSets n r e).filter (fun s => Eligible (s.image p))

def doublePairs (p : Pairing n r) (e : ℕ) : Finset (Finset (Fin n × Fin r)) :=
  (doubleSets n r e).filter (fun s => DoubleRows (s.image p))

def exceptionalPairs (p : Pairing n r) (e : ℕ) : Finset (Finset (Fin n × Fin r)) :=
  eligiblePairs p e \ doublePairs p e

theorem DoubleRows.eligible {s : Finset (Fin n × Fin r)} (hs : DoubleRows s) :
    Eligible s := by
  intro i
  rcases hs i with h | h <;> omega

theorem mem_eligibleSets {s : Finset (Fin n × Fin r)} :
    s ∈ eligibleSets n r e ↔ s.card = e ∧ Eligible s := by
  simp [eligibleSets]

theorem mem_doubleSets {s : Finset (Fin n × Fin r)} :
    s ∈ doubleSets n r e ↔ s.card = e ∧ DoubleRows s := by
  simp [doubleSets]

theorem mem_eligiblePairs {s : Finset (Fin n × Fin r)} {p : Pairing n r} :
    s ∈ eligiblePairs p e ↔ s.card = e ∧ Eligible s ∧ Eligible (s.image p) := by
  rw [eligiblePairs, mem_filter, mem_eligibleSets, and_assoc]

theorem mem_doublePairs {s : Finset (Fin n × Fin r)} {p : Pairing n r} :
    s ∈ doublePairs p e ↔ s.card = e ∧ DoubleRows s ∧ DoubleRows (s.image p) := by
  rw [doublePairs, mem_filter, mem_doubleSets, and_assoc]

theorem doubleSets_subset (n r e : ℕ) :
    doubleSets n r e ⊆ eligibleSets n r e := by
  intro s hs
  obtain ⟨hc,hd⟩ := mem_doubleSets.mp hs
  exact mem_eligibleSets.mpr ⟨hc, hd.eligible⟩

theorem doublePairs_subset (p : Pairing n r) (e : ℕ) :
    doublePairs p e ⊆ eligiblePairs p e := by
  intro s hs
  obtain ⟨hc,hd,hi⟩ := mem_doublePairs.mp hs
  exact mem_eligiblePairs.mpr ⟨hc, hd.eligible, hi.eligible⟩

end Virial.RandomMatching
