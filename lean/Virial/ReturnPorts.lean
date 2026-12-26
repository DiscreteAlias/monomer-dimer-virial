import Virial.Network
import Virial.Branches

/-!
# The actual available ports of a block

The two halves below are finsets of labels, so erasure describes an
internal step and image under site gives the genuine path-tree children.
-/
noncomputable section
namespace Virial.FirstReturn
open Crystal Spectral

variable {X : Type*} {n : ℕ}

abbrev Center (X : Type*) := X × Bool
def ctr (x : Port X n) : Center X := (x.1,x.2.1)
def site (c : Center X) (i : Color n) : Port X n := (c.1,c.2,i)
def label (x : Port X n) := x.2.2

@[simp] theorem ctr_site (c : Center X) (i : Color n) : ctr (site c i) = c := rfl
@[simp] theorem label_site (c : Center X) (i : Color n) : label (site c i) = i := rfl
@[simp] theorem site_ctr (x : Port X n) : site (ctr x) (label x) = x := rfl

theorem site_inj (c : Center X) : Function.Injective (site (n:=n) c) :=
  fun _ _ h => congrArg label h

def half (n : ℕ) (b : Bool) : Finset (Color n) := Finset.univ.image (Prod.mk b)

@[simp] theorem mem_half {i : Color n} {b : Bool} : i ∈ half n b ↔ i.1 = b := by
  rcases i with ⟨p,j⟩
  simp [half, eq_comm]

@[simp] theorem card_half (n : ℕ) (b : Bool) : (half n b).card = n := by
  unfold half
  rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
  simp

variable [DecidableEq X]

def free (r : Port X n) (l : List (Port X n)) (c : Center X) (b : Bool) :=
  (half n b).filter (fun i => site c i ∉ seen r l)

variable {r x : Port X n} {l : List (Port X n)} {c : Center X}
  {i : Color n} {b : Bool} {w : Wiring X n}

@[simp] theorem mem_free : i ∈ free r l c b ↔ i.1 = b ∧ site c i ∉ seen r l := by
  simp [free]

theorem free_le (r : Port X n) (l : List (Port X n)) (c : Center X) (b : Bool) :
    (free r l c b).card ≤ n :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (card_half _ _)

theorem free_lt (h : site c i ∈ seen r l) : (free r l c i.1).card < n := by
  have hs : free r l c i.1 ⊆ (half n i.1).erase i := by
    intro j hj
    obtain ⟨hp,hu⟩ := mem_free.mp hj
    exact Finset.mem_erase.mpr ⟨fun he => hu (he.symm ▸ h), mem_half.mpr hp⟩
  have hi := Finset.card_le_card hs
  have he : i ∈ half n i.1 := mem_half.mpr rfl
  rw [Finset.card_erase_of_mem he, card_half] at hi
  have := i.2.isLt
  omega

theorem seen_step (r x : Port X n) (l : List (Port X n)) :
    seen r (x::l) = insert x (seen r l) := by
  simp [seen, Finset.insert_comm]

theorem free_take (r : Port X n) (l : List (Port X n)) (c : Center X) (i : Color n) :
    free r (site c i::l) c i.1 = (free r l c i.1).erase i := by
  ext j
  simp [seen_step, (site_inj c).eq_iff]
  tauto

theorem free_other (r : Port X n) (l : List (Port X n)) (c : Center X) (i : Color n) :
    free r (site c i::l) c (!i.1) = free r l c (!i.1) := by
  ext j
  by_cases h : j = i
  · subst j; simp [seen_step]
  · simp [seen_step, (site_inj c).eq_iff, h]

theorem free_away (he : ctr x ≠ c) (r : Port X n) (l : List (Port X n)) (b : Bool) :
    free r (x::l) c b = free r l c b := by
  ext i
  have hn : site c i ≠ x := fun h => he (congrArg ctr h.symm)
  simp [seen_step, hn]

theorem children_eq (hv : Valid w.graph r l) (ht : tip r l = site c i) :
    children w.graph r l =
      (free r l c (!i.1)).image (site c) ∪
        (if w.mate (site c i) ∈ seen r l then ∅ else {w.mate (site c i)}) := by
  ext y
  rw [mem_children, Valid, ht, and_iff_right hv, Finset.mem_union]
  have hi : y ∈ (free r l c (!i.1)).image (site c) ↔
      ctr y = c ∧ i.1 ≠ (label y).1 ∧ y ∉ seen r l := by
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨he, hn⟩ := mem_free.mp hj
      refine ⟨rfl, ?_, hn⟩
      change i.1 ≠ j.1
      rw [he]
      simp
    · rintro ⟨rfl,ha,hb⟩
      refine Finset.mem_image.mpr ⟨label y, mem_free.mpr ⟨?_,hb⟩,rfl⟩
      cases hp : i.1 <;> cases hq : (label y).1 <;> simp_all
  rw [hi]
  change (((c.1 = y.1 ∧ c.2 = y.2.1 ∧ i.1 ≠ y.2.2.1) ∨ y = _) ∧ _) ↔ _
  have hc : ctr y = c ↔ c.1 = y.1 ∧ c.2 = y.2.1 := by
    rw [eq_comm]; exact Prod.ext_iff
  rw [hc]
  unfold label
  split <;> simp only [Finset.notMem_empty, Finset.mem_singleton] <;> grind

omit [DecidableEq X] in
theorem mate_ne (w : Wiring X n) (x : Port X n) : ctr (w.mate x) ≠ ctr x := by
  intro he
  have := congrArg Prod.snd he
  change (!x.2.1) = x.2.1 at this
  simp at this

theorem entered (hv : Valid w.graph r l) (ht : tip r l = site c i)
    (hm : w.mate (site c i) ∈ seen r l) :
    children w.graph r l = (free r l c (!i.1)).image (site c) := by
  rw [children_eq hv ht, if_pos hm, Finset.union_empty]

end Virial.FirstReturn
