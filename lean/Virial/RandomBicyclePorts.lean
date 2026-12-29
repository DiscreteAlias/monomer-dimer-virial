import Virial.RandomBicycleUnionTable
import Virial.RandomBicycleSlotRows

/-! Exploration with tagged left and right ports. The labels keep
parallel edges distinct. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle.Explore

abbrev Stub (n : ℕ) := Inverse.Stub n 9
abbrev Port (n : ℕ) := Vertex n × Fin 9

variable {n : ℕ} {p : Pairing n 9} {s u : EdgeSet n 9} {x y : Port n}

def L (a : Stub n) : Port n := (.inl a.1,a.2)
def R (a : Stub n) : Port n := (.inr a.1,a.2)
def lead (p : Pairing n 9) : Port n → Stub n
  | (.inl i,j) => (i,j)
  | (.inr i,j) => p.symm (i,j)

def peer (p : Pairing n 9) : Port n → Port n
  | (.inl i,j) => R (p (i,j))
  | (.inr i,j) => L (p.symm (i,j))

theorem ends (p : Pairing n 9) (x : Port n) :
    (x = L (lead p x) ∧ peer p x = R (p (lead p x))) ∨
    (x = R (p (lead p x)) ∧ peer p x = L (lead p x)) := by
  rcases x with ⟨i|i,j⟩ <;> simp [lead,peer,L,R]

theorem peer_ne (p : Pairing n 9) (x : Port n) : peer p x ≠ x := by
  rcases x with ⟨i|i,j⟩ <;> simp [peer,L,R]

theorem peer_lead (p : Pairing n 9) (x : Port n) : lead p (peer p x) = lead p x := by
  rcases x with ⟨i|i,j⟩ <;> simp [lead,peer,L,R]

theorem peer_agree {q : Pairing n 9} (he : peer p x = peer q x) :
    lead p x = lead q x ∧ p (lead p x) = q (lead q x) := by
  rcases x with ⟨i|i,j⟩ <;> simp [peer,L,R,lead,Prod.ext_iff] at he ⊢ <;> exact he

def live (p : Pairing n 9) (s : EdgeSet n 9) : Finset (Port n) :=
  univ.filter fun x => lead p x ∈ s

@[simp] theorem live_iff : x ∈ live p s ↔ lead p x ∈ s := by simp [live]

theorem live_erase (p : Pairing n 9) (s : EdgeSet n 9) (x : Port n) :
    live p (s.erase (lead p x)) = ((live p s).erase x).erase (peer p x) := by
  have he (z : Port n) : lead p z = lead p x ↔ z = x ∨ z = peer p x := by
    constructor
    · intro h
      rcases ends p z with ⟨h1,_⟩|⟨h1,_⟩ <;> rw [h] at h1 <;>
        rcases ends p x with ⟨h2,h3⟩|⟨h2,h3⟩
      · exact Or.inl (h1.trans h2.symm)
      · exact Or.inr (h1.trans h3.symm)
      · exact Or.inr (h1.trans h3.symm)
      · exact Or.inl (h1.trans h2.symm)
    · rintro (rfl|rfl)
      · rfl
      · exact peer_lead _ _
  ext z
  simp only [live_iff,mem_erase,ne_eq,he]
  tauto

def front (p : Pairing n 9) (s : EdgeSet n 9) (D : Finset (Vertex n)) :=
  (live p s).filter fun x => x.1 ∈ D

@[simp] theorem front_iff {D : Finset (Vertex n)} :
    x ∈ front p s D ↔ lead p x ∈ s ∧ x.1 ∈ D := by simp [front]

theorem live_count (p : Pairing n 9) (s : EdgeSet n 9) : (live p s).card ≤ 2*s.card := by
  have hs : live p s ⊆ s.image L ∪ s.image (fun i => R (p i)) := by
    intro z hz
    have hh := live_iff.mp hz
    rcases ends p z with ⟨he,_⟩|⟨he,_⟩
    · exact mem_union_left _ (mem_image.mpr ⟨_,hh,he.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,hh,he.symm⟩)
  rw [two_mul]
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

end Virial.RandomMatching.Bicycle.Explore
